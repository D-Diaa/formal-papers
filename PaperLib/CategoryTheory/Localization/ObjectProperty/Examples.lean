/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Orthogonal
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Concrete Module and Abelian-Group Examples for Object Properties

This module provides concrete module-theoretic and abelian-group examples and counterexamples for
right and left approximations, contravariant, covariant, and functorial finiteness, and
single-object Hom-orthogonal classes:

- In `ModuleCat.{0} (ZMod 4)` ($\mathrm{Mod}(\mathbb{Z}/4\mathbb{Z})$), the proper, nonzero class
  `PaperLib.CategoryTheory.Localization.twoTorsionModZMod4` of `2`-torsion modules admits universal
  right approximations via the kernel inclusion `twoTorsionKerSubmodule X ↪ X` and universal left
  approximations via the quotient projection `X ↠ X ⧸ twoTorsionRangeSubmodule X` for every `X`,
  and is therefore functorially finite, whereas the zero morphisms into and out of `ℤ/4ℤ` fail to
  be right or left approximations despite having `2`-torsion source and target.
- In `ModuleCat.{0} (ZMod 4)`, the class `PaperLib.CategoryTheory.Localization.finiteModZMod4` of
  finite `ℤ/4ℤ`-modules contains nonzero modules (`ℤ/4ℤ`), yet is neither contravariantly finite
  nor covariantly finite (and hence not functorially finite), witnessed on the countable product
  `ℕ → ZMod 4`.
- In `AddCommGrpCat.{0}` ($\mathrm{Ab}$), `ℤ` belongs to `rightOrthogonalObj (ZMod 2)` and `ZMod 2`
  belongs to `leftOrthogonalObj ℤ`, whereas `ℤ` belongs neither to `rightOrthogonalObj ℤ` nor to
  `leftOrthogonalObj ℤ`.

## Main definitions

* `PaperLib.CategoryTheory.Localization.twoTorsionModZMod4`,
  `PaperLib.CategoryTheory.Localization.twoTorsionKerSubmodule`,
  `PaperLib.CategoryTheory.Localization.twoTorsionRangeSubmodule`:
  the `2`-torsion object property on `ModuleCat.{0} (ZMod 4)` together with the kernel submodule
  `ker(2 • id_X)` and image submodule `range(2 • id_X)`.
* `PaperLib.CategoryTheory.Localization.finiteModZMod4`:
  the object property of finite `ℤ/4ℤ`-modules in `ModuleCat.{0} (ZMod 4)`.

## Main results

* `PaperLib.CategoryTheory.Localization.twoTorsionModZMod4_kerSubmodule`,
  `PaperLib.CategoryTheory.Localization.twoTorsionModZMod4_quotient_rangeSubmodule`,
  `PaperLib.CategoryTheory.Localization.not_twoTorsionModZMod4_self`,
  `PaperLib.CategoryTheory.Localization.not_isZero_twoTorsionKerSubmodule_zmod4`,
  `PaperLib.CategoryTheory.Localization.nontrivial_moduleCat_zmod4`:
  structural properties of the `2`-torsion class and nontriviality of `ModuleCat.{0} (ZMod 4)`.
* `PaperLib.CategoryTheory.Localization.isRightApproximation_twoTorsionKerSubmodule_subtype`,
  `PaperLib.CategoryTheory.Localization.isLeftApproximation_twoTorsionRangeSubmodule_mkQ`,
  `PaperLib.CategoryTheory.Localization.isContravariantlyFinite_twoTorsionModZMod4`,
  `PaperLib.CategoryTheory.Localization.isCovariantlyFinite_twoTorsionModZMod4`,
  `PaperLib.CategoryTheory.Localization.isFunctoriallyFinite_twoTorsionModZMod4`:
  universal right and left `2`-torsion approximations for every `ℤ/4ℤ`-module `X` and functorial
  finiteness of `twoTorsionModZMod4`.
* `PaperLib.CategoryTheory.Localization.not_isRightApproximation_zero_twoTorsion_zmod4`,
  `PaperLib.CategoryTheory.Localization.not_isLeftApproximation_zero_twoTorsion_zmod4`,
  `PaperLib.CategoryTheory.Localization.finiteModZMod4_self`,
  `PaperLib.CategoryTheory.Localization.not_isContravariantlyFinite_finiteModZMod4`,
  `PaperLib.CategoryTheory.Localization.not_isCovariantlyFinite_finiteModZMod4`,
  `PaperLib.CategoryTheory.Localization.not_isFunctoriallyFinite_finiteModZMod4`:
  failure of zero morphisms on `ℤ/4ℤ` to form `2`-torsion approximations and failure of
  `finiteModZMod4` to be contravariantly, covariantly, or functorially finite.
* `PaperLib.CategoryTheory.Localization.nontrivial_addCommGrpCat`,
  `PaperLib.CategoryTheory.Localization.rightOrthogonalObj_zmod2_int`,
  `PaperLib.CategoryTheory.Localization.leftOrthogonalObj_int_zmod2`,
  `PaperLib.CategoryTheory.Localization.not_rightOrthogonalObj_int_self`,
  `PaperLib.CategoryTheory.Localization.not_leftOrthogonalObj_int_self`:
  concrete Hom-orthogonality and non-orthogonality relations between `ℤ/2ℤ` and `ℤ` in
  `AddCommGrpCat.{0}`.

## References

* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras* (1995),
  Cambridge Studies in Advanced Mathematics, vol. 36, Cambridge University Press,
  ISBN 978-0-521-41134-9.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed., Graduate Texts in
  Mathematics, vol. 5, Springer-Verlag, New York, ISBN 978-0-387-98403-2,
  doi:10.1007/978-1-4757-4721-8, MR1712872.

## Tags

object property, right approximation, left approximation, functorially finite, Hom-orthogonal,
module category, abelian groups
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  PaperLib.CategoryTheory.ObjectProperty

namespace PaperLib.CategoryTheory.Localization

/-! ### 1. Approximation and Finiteness Examples in `Mod(ℤ/4ℤ)` -/

section ModuleCatZMod4Examples

/-- The object property of `2`-torsion modules `{M ∈ Mod(ℤ/4ℤ) | ∀ x ∈ M, 2 • x = 0}` in
`ModuleCat.{0} (ZMod 4)`. -/
@[expose]
def twoTorsionModZMod4 : ObjectProperty (ModuleCat.{0} (ZMod 4)) :=
  fun M ↦ ∀ x : M, (2 : ZMod 4) • x = 0

/-- Definitional unfolding of `twoTorsionModZMod4`. -/
lemma twoTorsionModZMod4_def :
    twoTorsionModZMod4 = fun (M : ModuleCat.{0} (ZMod 4)) ↦ ∀ x : M, (2 : ZMod 4) • x = 0 := rfl

/-- A `ℤ/4ℤ`-module `M` satisfies `twoTorsionModZMod4` if and only if `(2 : ZMod 4) • x = 0` for
every `x : M`. -/
lemma twoTorsionModZMod4_iff (M : ModuleCat.{0} (ZMod 4)) :
    twoTorsionModZMod4 M ↔ ∀ x : M, (2 : ZMod 4) • x = 0 := Iff.rfl

/-- For `X : ModuleCat.{0} (ZMod 4)`, the `2`-torsion kernel submodule `ker(2 • id_X)`. -/
@[expose]
def twoTorsionKerSubmodule (X : ModuleCat.{0} (ZMod 4)) : Submodule (ZMod 4) X :=
  LinearMap.ker ((2 : ZMod 4) • LinearMap.id)

/-- Definitional unfolding of `twoTorsionKerSubmodule`. -/
lemma twoTorsionKerSubmodule_def (X : ModuleCat.{0} (ZMod 4)) :
    twoTorsionKerSubmodule X = LinearMap.ker ((2 : ZMod 4) • LinearMap.id) := rfl

/-- An element `x : X` belongs to `twoTorsionKerSubmodule X` if and only if
`(2 : ZMod 4) • x = 0`. -/
@[grind =]
lemma mem_twoTorsionKerSubmodule_iff (X : ModuleCat.{0} (ZMod 4)) (x : X) :
    x ∈ twoTorsionKerSubmodule X ↔ (2 : ZMod 4) • x = 0 := by
  simp only [twoTorsionKerSubmodule, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]

/-- For `X : ModuleCat.{0} (ZMod 4)`, the `2`-multiple image submodule `range(2 • id_X) = 2X`. -/
@[expose]
def twoTorsionRangeSubmodule (X : ModuleCat.{0} (ZMod 4)) : Submodule (ZMod 4) X :=
  LinearMap.range ((2 : ZMod 4) • LinearMap.id)

/-- Definitional unfolding of `twoTorsionRangeSubmodule`. -/
lemma twoTorsionRangeSubmodule_def (X : ModuleCat.{0} (ZMod 4)) :
    twoTorsionRangeSubmodule X = LinearMap.range ((2 : ZMod 4) • LinearMap.id) := rfl

/-- An element `x : X` belongs to `twoTorsionRangeSubmodule X` if and only if
`(2 : ZMod 4) • y = x` for some `y : X`. -/
lemma mem_twoTorsionRangeSubmodule_iff (X : ModuleCat.{0} (ZMod 4)) (x : X) :
    x ∈ twoTorsionRangeSubmodule X ↔ ∃ y : X, (2 : ZMod 4) • y = x := by
  simp only [twoTorsionRangeSubmodule, LinearMap.mem_range, LinearMap.smul_apply,
    LinearMap.id_apply]

/-- For every `X : ModuleCat.{0} (ZMod 4)`, the kernel submodule `twoTorsionKerSubmodule X` belongs
to `twoTorsionModZMod4`. -/
theorem twoTorsionModZMod4_kerSubmodule (X : ModuleCat.{0} (ZMod 4)) :
    twoTorsionModZMod4 (ModuleCat.of (ZMod 4) (twoTorsionKerSubmodule X)) := by
  rw [twoTorsionModZMod4_iff]
  intro x
  exact Subtype.ext ((mem_twoTorsionKerSubmodule_iff X x.1).mp x.2)

/-- For every `X : ModuleCat.{0} (ZMod 4)`, the quotient `X ⧸ twoTorsionRangeSubmodule X` belongs
to `twoTorsionModZMod4`. -/
theorem twoTorsionModZMod4_quotient_rangeSubmodule (X : ModuleCat.{0} (ZMod 4)) :
    twoTorsionModZMod4 (ModuleCat.of (ZMod 4) (X ⧸ twoTorsionRangeSubmodule X)) := by
  rw [twoTorsionModZMod4_iff]
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (twoTorsionRangeSubmodule X) y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    mem_twoTorsionRangeSubmodule_iff]
  exact ⟨x, rfl⟩

/-- The regular module `ℤ/4ℤ` does not belong to `twoTorsionModZMod4`. -/
theorem not_twoTorsionModZMod4_self :
    ¬ twoTorsionModZMod4 (ModuleCat.of (ZMod 4) (ZMod 4)) := by
  rw [twoTorsionModZMod4_iff]
  exact fun h ↦ absurd (h (1 : ZMod 4)) (by decide)

private lemma twoTorsionKerSubmodule_zmod4_ne_self :
    ModuleCat.of (ZMod 4) (twoTorsionKerSubmodule (ModuleCat.of (ZMod 4) (ZMod 4))) ≠
      ModuleCat.of (ZMod 4) (ZMod 4) := fun h ↦
  not_twoTorsionModZMod4_self
    (Eq.mp (congr_arg twoTorsionModZMod4 h) (twoTorsionModZMod4_kerSubmodule _))

private lemma twoTorsionKerSubmodule_subtype_zmod4_ne_zero :
    (ModuleCat.ofHom (twoTorsionKerSubmodule (ModuleCat.of (ZMod 4) (ZMod 4))).subtype :
      ModuleCat.of (ZMod 4) (twoTorsionKerSubmodule (ModuleCat.of (ZMod 4) (ZMod 4))) ⟶
        ModuleCat.of (ZMod 4) (ZMod 4)) ≠ 0 := by
  intro h
  have hmem : (2 : ZMod 4) ∈ twoTorsionKerSubmodule (ModuleCat.of (ZMod 4) (ZMod 4)) := by
    rw [mem_twoTorsionKerSubmodule_iff]
    decide
  exact absurd (congr(($h).hom ⟨(2 : ZMod 4), hmem⟩) : (2 : ZMod 4) = 0) (by decide)

private lemma twoTorsionRangeSubmodule_mkQ_zmod4_ne_zero :
    (ModuleCat.ofHom (twoTorsionRangeSubmodule (ModuleCat.of (ZMod 4) (ZMod 4))).mkQ :
      ModuleCat.of (ZMod 4) (ZMod 4) ⟶
        ModuleCat.of (ZMod 4)
          (ZMod 4 ⧸ twoTorsionRangeSubmodule (ModuleCat.of (ZMod 4) (ZMod 4)))) ≠ 0 := by
  intro h
  have h0 :
      (twoTorsionRangeSubmodule (ModuleCat.of (ZMod 4) (ZMod 4))).mkQ (1 : ZMod 4) = 0 :=
    congr(($h).hom (1 : ZMod 4))
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_twoTorsionRangeSubmodule_iff] at h0
  obtain ⟨y, hy⟩ := h0
  have hdec : ∀ z : ZMod 4, (2 : ZMod 4) * z ≠ 1 := by decide
  exact hdec y (by simpa [smul_eq_mul] using hy)

/-- The `2`-torsion submodule `ker(2 • id_{ℤ/4ℤ})` of `ℤ/4ℤ` is a nonzero object of
`ModuleCat.{0} (ZMod 4)`. -/
theorem not_isZero_twoTorsionKerSubmodule_zmod4 :
    ¬ IsZero (ModuleCat.of (ZMod 4)
      (twoTorsionKerSubmodule (ModuleCat.of (ZMod 4) (ZMod 4)))) :=
  fun hZ ↦ twoTorsionKerSubmodule_subtype_zmod4_ne_zero (hZ.eq_of_src _ _)

/-- The category `ModuleCat.{0} (ZMod 4)` of `ℤ/4ℤ`-modules is nontrivial. -/
scoped instance nontrivial_moduleCat_zmod4 : Nontrivial (ModuleCat.{0} (ZMod 4)) :=
  ⟨⟨ModuleCat.of (ZMod 4) (twoTorsionKerSubmodule (ModuleCat.of (ZMod 4) (ZMod 4))),
    ModuleCat.of (ZMod 4) (ZMod 4), twoTorsionKerSubmodule_zmod4_ne_self⟩⟩

/-- For every `X : ModuleCat.{0} (ZMod 4)`, the kernel submodule inclusion
`twoTorsionKerSubmodule X ↪ X` is a right `twoTorsionModZMod4`-approximation of `X`. -/
theorem isRightApproximation_twoTorsionKerSubmodule_subtype (X : ModuleCat.{0} (ZMod 4)) :
    IsRightApproximation twoTorsionModZMod4
      (ModuleCat.ofHom (twoTorsionKerSubmodule X).subtype :
        ModuleCat.of (ZMod 4) (twoTorsionKerSubmodule X) ⟶ X) := by
  rw [isRightApproximation_iff]
  refine ⟨twoTorsionModZMod4_kerSubmodule X, fun A' hA' g ↦ ?_⟩
  refine ⟨ModuleCat.ofHom (g.hom.codRestrict (twoTorsionKerSubmodule X) fun u ↦ ?_), by ext u; rfl⟩
  rw [mem_twoTorsionKerSubmodule_iff, ← map_smul, (twoTorsionModZMod4_iff A').mp hA' u, map_zero]

/-- For every `X : ModuleCat.{0} (ZMod 4)`, the quotient projection
`X ↠ X ⧸ twoTorsionRangeSubmodule X` is a left `twoTorsionModZMod4`-approximation of `X`. -/
theorem isLeftApproximation_twoTorsionRangeSubmodule_mkQ (X : ModuleCat.{0} (ZMod 4)) :
    IsLeftApproximation twoTorsionModZMod4
      (ModuleCat.ofHom (twoTorsionRangeSubmodule X).mkQ :
        X ⟶ ModuleCat.of (ZMod 4) (X ⧸ twoTorsionRangeSubmodule X)) := by
  rw [isLeftApproximation_iff]
  refine ⟨twoTorsionModZMod4_quotient_rangeSubmodule X, fun B' hB' g ↦ ?_⟩
  refine ⟨ModuleCat.ofHom ((twoTorsionRangeSubmodule X).liftQ g.hom ?_), by ext x; rfl⟩
  intro y hy
  obtain ⟨x, rfl⟩ := (mem_twoTorsionRangeSubmodule_iff X y).mp hy
  rw [LinearMap.mem_ker, map_smul]
  exact (twoTorsionModZMod4_iff B').mp hB' (g x)

/-- The `2`-torsion class `twoTorsionModZMod4` is contravariantly finite in
`ModuleCat.{0} (ZMod 4)`. -/
instance instIsContravariantlyFiniteTwoTorsionModZMod4 :
    IsContravariantlyFinite twoTorsionModZMod4 where
  exists_rightApproximation X :=
    ⟨_, _, isRightApproximation_twoTorsionKerSubmodule_subtype X⟩

/-- The `2`-torsion class `twoTorsionModZMod4` is contravariantly finite in
`ModuleCat.{0} (ZMod 4)`. -/
theorem isContravariantlyFinite_twoTorsionModZMod4 :
    IsContravariantlyFinite twoTorsionModZMod4 := inferInstance

/-- The `2`-torsion class `twoTorsionModZMod4` is covariantly finite in
`ModuleCat.{0} (ZMod 4)`. -/
instance instIsCovariantlyFiniteTwoTorsionModZMod4 :
    IsCovariantlyFinite twoTorsionModZMod4 where
  exists_leftApproximation X :=
    ⟨_, _, isLeftApproximation_twoTorsionRangeSubmodule_mkQ X⟩

/-- The `2`-torsion class `twoTorsionModZMod4` is covariantly finite in
`ModuleCat.{0} (ZMod 4)`. -/
theorem isCovariantlyFinite_twoTorsionModZMod4 :
    IsCovariantlyFinite twoTorsionModZMod4 := inferInstance

/-- The `2`-torsion class `twoTorsionModZMod4` is functorially finite in
`ModuleCat.{0} (ZMod 4)`. -/
instance instIsFunctoriallyFiniteTwoTorsionModZMod4 :
    IsFunctoriallyFinite twoTorsionModZMod4 where

/-- The `2`-torsion class `twoTorsionModZMod4` is functorially finite in
`ModuleCat.{0} (ZMod 4)`. -/
theorem isFunctoriallyFinite_twoTorsionModZMod4 :
    IsFunctoriallyFinite twoTorsionModZMod4 := inferInstance

/-- The zero morphism `0 : ker(2 • id_{ℤ/4ℤ}) ⟶ ℤ/4ℤ` has source in `twoTorsionModZMod4` but is
not a right `twoTorsionModZMod4`-approximation of `ℤ/4ℤ`. -/
theorem not_isRightApproximation_zero_twoTorsion_zmod4 :
    ¬ IsRightApproximation twoTorsionModZMod4
      (0 : ModuleCat.of (ZMod 4) (twoTorsionKerSubmodule (ModuleCat.of (ZMod 4) (ZMod 4))) ⟶
        ModuleCat.of (ZMod 4) (ZMod 4)) := by
  intro h0
  let X := ModuleCat.of (ZMod 4) (ZMod 4)
  obtain ⟨k, hk⟩ := h0.exists_comp_eq (twoTorsionModZMod4_kerSubmodule X)
    (ModuleCat.ofHom (twoTorsionKerSubmodule X).subtype)
  rw [Limits.comp_zero] at hk
  exact twoTorsionKerSubmodule_subtype_zmod4_ne_zero hk.symm

/-- The zero morphism `0 : ℤ/4ℤ ⟶ (ℤ/4ℤ) ⧸ 2(ℤ/4ℤ)` has target in `twoTorsionModZMod4` but is
not a left `twoTorsionModZMod4`-approximation of `ℤ/4ℤ`. -/
theorem not_isLeftApproximation_zero_twoTorsion_zmod4 :
    ¬ IsLeftApproximation twoTorsionModZMod4
      (0 : ModuleCat.of (ZMod 4) (ZMod 4) ⟶
        ModuleCat.of (ZMod 4)
          (ZMod 4 ⧸ twoTorsionRangeSubmodule (ModuleCat.of (ZMod 4) (ZMod 4)))) := by
  intro h0
  let X := ModuleCat.of (ZMod 4) (ZMod 4)
  obtain ⟨k, hk⟩ := h0.exists_comp_eq (twoTorsionModZMod4_quotient_rangeSubmodule X)
    (ModuleCat.ofHom (twoTorsionRangeSubmodule X).mkQ)
  rw [Limits.zero_comp] at hk
  exact twoTorsionRangeSubmodule_mkQ_zmod4_ne_zero hk.symm

/-- The object property of finite `ℤ/4ℤ`-modules `{M ∈ Mod(ℤ/4ℤ) | Finite M}` in
`ModuleCat.{0} (ZMod 4)`. -/
@[expose]
def finiteModZMod4 : ObjectProperty (ModuleCat.{0} (ZMod 4)) :=
  fun M ↦ Finite M

/-- Definitional unfolding of `finiteModZMod4`. -/
lemma finiteModZMod4_def :
    finiteModZMod4 = fun (M : ModuleCat.{0} (ZMod 4)) ↦ Finite M := rfl

/-- A `ℤ/4ℤ`-module `M` satisfies `finiteModZMod4` if and only if its underlying type is
`Finite`. -/
@[simp, grind =]
lemma finiteModZMod4_iff (M : ModuleCat.{0} (ZMod 4)) :
    finiteModZMod4 M ↔ Finite M := Iff.rfl

/-- The regular module `ℤ/4ℤ` belongs to `finiteModZMod4`. -/
theorem finiteModZMod4_self : finiteModZMod4 (ModuleCat.of (ZMod 4) (ZMod 4)) := by
  rw [finiteModZMod4_iff]
  exact inferInstanceAs (Finite (ZMod 4))

/-- The class `finiteModZMod4` of finite `ℤ/4ℤ`-modules is not contravariantly finite in
`ModuleCat.{0} (ZMod 4)`. -/
theorem not_isContravariantlyFinite_finiteModZMod4 :
    ¬ IsContravariantlyFinite finiteModZMod4 := by
  intro h
  let M4 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4)
  let X : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ℕ → ZMod 4)
  obtain ⟨A, f, hf⟩ := h.exists_rightApproximation X
  have : Finite A := (finiteModZMod4_iff A).mp hf.prop
  let e (n : ℕ) : M4 ⟶ X :=
    ModuleCat.ofHom (LinearMap.single (ZMod 4) (fun _ : ℕ ↦ ZMod 4) n)
  let lift (n : ℕ) : M4 ⟶ A := hf.lift finiteModZMod4_self (e n)
  have hinj : Function.Injective (fun n : ℕ ↦ (lift n).hom (1 : ZMod 4)) := by
    intro m n hmn
    have heval : f.hom ((lift m).hom (1 : ZMod 4)) m = f.hom ((lift n).hom (1 : ZMod 4)) m :=
      congr_arg (fun a : A ↦ f.hom a m) hmn
    have hm : f.hom ((lift m).hom (1 : ZMod 4)) = Pi.single m (1 : ZMod 4) :=
      congr(($(hf.lift_comp finiteModZMod4_self (e m))).hom (1 : ZMod 4))
    have hn : f.hom ((lift n).hom (1 : ZMod 4)) = Pi.single n (1 : ZMod 4) :=
      congr(($(hf.lift_comp finiteModZMod4_self (e n))).hom (1 : ZMod 4))
    rw [hm, hn, Pi.single_eq_same] at heval
    by_contra hne
    rw [Pi.single_eq_of_ne' (Ne.symm hne)] at heval
    exact absurd heval (by decide)
  exact Infinite.not_finite (Finite.of_injective _ hinj)

/-- The class `finiteModZMod4` of finite `ℤ/4ℤ`-modules is not covariantly finite in
`ModuleCat.{0} (ZMod 4)`. -/
theorem not_isCovariantlyFinite_finiteModZMod4 :
    ¬ IsCovariantlyFinite finiteModZMod4 := by
  intro h
  let M4 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4)
  let X : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ℕ → ZMod 4)
  obtain ⟨B, f, hf⟩ := h.exists_leftApproximation X
  have : Finite B := (finiteModZMod4_iff B).mp hf.prop
  let proj (n : ℕ) : X ⟶ M4 :=
    ModuleCat.ofHom (LinearMap.proj (R := ZMod 4) n : (ℕ → ZMod 4) →ₗ[ZMod 4] ZMod 4)
  let desc (n : ℕ) : B ⟶ M4 := hf.desc finiteModZMod4_self (proj n)
  have : Finite (B → ZMod 4) := Pi.finite
  have hinj : Function.Injective (fun n : ℕ ↦ ((desc n).hom : B → ZMod 4)) := by
    intro m n hmn
    have heval : (desc m).hom (f.hom (Pi.single m (1 : ZMod 4))) =
        (desc n).hom (f.hom (Pi.single m (1 : ZMod 4))) := congr_fun hmn _
    have hm : (desc m).hom (f.hom (Pi.single m (1 : ZMod 4))) =
        (Pi.single m (1 : ZMod 4) : ℕ → ZMod 4) m :=
      congr(($(hf.comp_desc finiteModZMod4_self (proj m))).hom (Pi.single m (1 : ZMod 4)))
    have hn : (desc n).hom (f.hom (Pi.single m (1 : ZMod 4))) =
        (Pi.single m (1 : ZMod 4) : ℕ → ZMod 4) n :=
      congr(($(hf.comp_desc finiteModZMod4_self (proj n))).hom (Pi.single m (1 : ZMod 4)))
    rw [hm, hn, Pi.single_eq_same] at heval
    by_contra hne
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at heval
    exact absurd heval (by decide)
  exact Infinite.not_finite (Finite.of_injective _ hinj)

/-- The class `finiteModZMod4` of finite `ℤ/4ℤ`-modules is not functorially finite in
`ModuleCat.{0} (ZMod 4)`. -/
theorem not_isFunctoriallyFinite_finiteModZMod4 :
    ¬ IsFunctoriallyFinite finiteModZMod4 :=
  fun h ↦ not_isContravariantlyFinite_finiteModZMod4 h.toIsContravariantlyFinite

end ModuleCatZMod4Examples

/-! ### 2. Hom-Orthogonality Examples in `Ab` -/

section AddCommGrpCatOrthogonalExamples

private lemma zmod2_ne_int_addCommGrpCat :
    (AddCommGrpCat.of (ZMod 2) : AddCommGrpCat.{0}) ≠ AddCommGrpCat.of ℤ := by
  intro h
  have : Finite ℤ := Eq.mp (congr_arg (fun G : AddCommGrpCat.{0} ↦ Finite G) h)
    (inferInstance : Finite (ZMod 2))
  exact not_finite ℤ

private lemma nontrivial_end_addCommGrpCat_int :
    Nontrivial (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) :=
  ⟨⟨𝟙 _, 0, fun h ↦ one_ne_zero (congr($h (1 : ℤ)))⟩⟩

/-- The category `AddCommGrpCat.{0}` of abelian groups is nontrivial. -/
scoped instance nontrivial_addCommGrpCat : Nontrivial AddCommGrpCat.{0} :=
  ⟨⟨AddCommGrpCat.of (ZMod 2), AddCommGrpCat.of ℤ, zmod2_ne_int_addCommGrpCat⟩⟩

/-- In `AddCommGrpCat.{0}`, `ℤ` belongs to the right Hom-orthogonal `rightOrthogonalObj (ZMod 2)`
because every group homomorphism `ℤ/2ℤ →+ ℤ` vanishes. -/
theorem rightOrthogonalObj_zmod2_int :
    rightOrthogonalObj (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of ℤ) := by
  rw [rightOrthogonalObj_iff]
  intro f
  ext x
  have hx : ∀ z : ZMod 2, (2 : ℤ) • z = 0 := by decide
  have hf := congr_arg f.hom (hx x)
  rw [map_zsmul, map_zero, zsmul_eq_mul] at hf
  exact (mul_eq_zero.mp hf).resolve_left (by decide)

/-- In `AddCommGrpCat.{0}`, `ℤ/2ℤ` belongs to the left Hom-orthogonal `leftOrthogonalObj ℤ`. -/
theorem leftOrthogonalObj_int_zmod2 :
    leftOrthogonalObj (AddCommGrpCat.of ℤ) (AddCommGrpCat.of (ZMod 2)) :=
  (leftOrthogonalObj_iff_rightOrthogonalObj _ _).mpr rightOrthogonalObj_zmod2_int

/-- In `AddCommGrpCat.{0}`, `ℤ` does not belong to `rightOrthogonalObj ℤ`. -/
theorem not_rightOrthogonalObj_int_self :
    ¬ rightOrthogonalObj (AddCommGrpCat.of ℤ) (AddCommGrpCat.of ℤ) := by
  have := nontrivial_end_addCommGrpCat_int
  exact not_rightOrthogonalObj_self (AddCommGrpCat.of ℤ)

/-- In `AddCommGrpCat.{0}`, `ℤ` does not belong to `leftOrthogonalObj ℤ`. -/
theorem not_leftOrthogonalObj_int_self :
    ¬ leftOrthogonalObj (AddCommGrpCat.of ℤ) (AddCommGrpCat.of ℤ) := by
  have := nontrivial_end_addCommGrpCat_int
  exact not_leftOrthogonalObj_self (AddCommGrpCat.of ℤ)

end AddCommGrpCatOrthogonalExamples

end PaperLib.CategoryTheory.Localization
