/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Triangulated
public import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Resolving.Basic
public import Mathlib.CategoryTheory.Triangulated.Triangulated

import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.FullSubcategory
import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Basic
import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated
import TauCeti.CategoryTheory.GrothendieckGroup.Graded
import TauCeti.CategoryTheory.GrothendieckGroup.Resolving
import TauCeti.CategoryTheory.Exact.Resolving
import TauCeti.CategoryTheory.Exact.Graded.FullSubcategory
import TauCeti.CategoryTheory.Exact.ExtensionClosed
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Specialization
import TauCeti.Algebra.Category.GradedVectorSpace.LaurentK0
import TauCeti.Algebra.Category.GradedVectorSpace.ForgetGrading
import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
import TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.Basic
import TauCeti.CategoryTheory.Shift.CommShift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Abel

/-!
# Interoperability Between Graded Triangulated `K₀`, Graded Exact `K₀`, and Resolving Subcategories

This module develops cross-stack interoperability between Laurent-graded triangulated Grothendieck
groups (`TauCeti.LaurentTriangulatedK0`), graded exact Grothendieck groups of shift-stable
extension-closed full subcategories (`TauCeti.GradedExactStructure.toUngraded`,
`TauCeti.LaurentK0`), and graded resolution equivalences for resolving subcategories
(`TauCeti.GradedExactStructure.IsResolving.laurentResolutionEquiv`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `CategoryTheory.LaurentK0BeckChevInterop.laurentTriangulatedK0_shiftSign_specialization`:
  `ℤ[T, T⁻¹]`-linear specialization identity for `TauCeti.LaurentTriangulatedK0` at any unit
  `ε : ℤˣ`, together with sharp corollaries at `ε = 1` and `ε = -1`, extensionality out of
  `LaurentSpecialization ε (LaurentTriangulatedK0 C e)`, naturality of `forgetGrading`, and the
  canonical `ℤ`-linear equivalence `laurentTriangulatedK0NegOneEquiv` when `e.functor ≅ ⟦1⟧`.
* `CategoryTheory.LaurentK0BeckChevInterop.laurentTriangulatedK0_boundedTriangle_altSum`:
  bounded distinguished-triangle alternating-sum and filtration-tower identities in
  `TauCeti.LaurentTriangulatedK0`, together with octahedral cone-additivity and alternating-sum
  identities for `CategoryTheory.Triangulated.Octahedron` and their specializations at `ε = ±1`.
* `CategoryTheory.LaurentK0BeckChevInterop.gradedExact_toUngraded_shiftInvariance_simp`:
  shift-invariance and transport API bridging `TauCeti.GradedExactStructure.toUngraded`,
  `TauCeti.LaurentK0.ofExactK0`, `T n`-scaling, `shiftZPow`, and `TauCeti.LaurentK0.forgetGrading`
  at `T = 1`, as well as specialization at arbitrary `ε : ℤˣ`.
* `CategoryTheory.LaurentK0BeckChevInterop.laurentResolutionEquiv_forgetGrading_ungraded_simp`:
  compatibility of `TauCeti.GradedExactStructure.IsResolving.laurentResolutionEquiv` with
  `TauCeti.GradedExactStructure.forgetGrading_foldAlternating`,
  `TauCeti.ExactStructure.IsResolving.resolutionEquiv`, `toUngraded`, shift-specialization of
  `foldAlternating` at `ε = ±1`, and naturality with `LaurentK0.map` and `LaurentK0.mapEquiv`.
* Concrete non-degenerate witnesses on finite-dimensional graded `ℚ`-vector spaces and on the
  bounded homotopy category of finite-dimensional `ℚ`-vector spaces.
-/

public section

namespace CategoryTheory.LaurentK0BeckChevInterop

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open TauCeti
open LaurentPolynomial hiding C

universe w w' w'' v v' v'' u u' u''

/-! ### Auxiliary sign arithmetic -/

private lemma neg_one_units_zpow_val (n : ℤ) :
    (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = (n.negOnePow : ℤ) := by
  cases n with
  | ofNat k =>
    simp [Units.val_pow_eq_pow_val, Int.negOnePow_def]
  | negSucc k =>
    simp [zpow_negSucc, Int.negOnePow_def]

/-! ### Section 1: Specialization, shift-sign identities, and `T = -1` equivalence for
`LaurentTriangulatedK0` -/

section TriangulatedSpecialization

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  (e : C ≌ C) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]

/-- **`ℤ[T, T⁻¹]`-linear specialization identity for graded triangulated `K₀`.**
Specializing `(T n) • ofTriangulatedK0 e x` at any unit `ε : ℤˣ` multiplies the specialized class
by `ε ^ n`. -/
theorem laurentTriangulatedK0_shiftSign_specialization (ε : ℤˣ) (n : ℤ)
    (x : TriangulatedK0 C) :
    LaurentSpecialization.mk ε
        ((T n : LaurentPolynomial ℤ) • LaurentTriangulatedK0.ofTriangulatedK0 e x) =
      ((ε ^ n : ℤˣ) : ℤ) •
        LaurentSpecialization.mk ε (LaurentTriangulatedK0.ofTriangulatedK0 e x) := by
  rw [map_smul, LaurentSpecialization.mk_smul, laurentEval_T]

/-- Specializing an arbitrary `LaurentTriangulatedK0` class scaled by `T n` at `ε : ℤˣ` scales
the specialized class by `ε ^ n`. -/
theorem laurentTriangulatedK0_mk_T_smul (ε : ℤˣ) (n : ℤ) (x : LaurentTriangulatedK0 C e) :
    LaurentSpecialization.mk ε ((T n : LaurentPolynomial ℤ) • x) =
      ((ε ^ n : ℤˣ) : ℤ) • LaurentSpecialization.mk ε x := by
  obtain ⟨z, rfl⟩ := (LaurentTriangulatedK0.ofTriangulatedK0 e).surjective x
  exact laurentTriangulatedK0_shiftSign_specialization e ε n z

/-- Under specialization at `ε : ℤˣ`, the `n`-th power of the grading shift `shiftZPow e n` acts
on `ofTriangulatedK0 e x` by `ε ^ n`. -/
theorem laurentTriangulatedK0_mk_ofTriangulatedK0_shiftZPow (ε : ℤˣ) (n : ℤ)
    (x : TriangulatedK0 C) :
    LaurentSpecialization.mk ε
        (LaurentTriangulatedK0.ofTriangulatedK0 e (TriangulatedK0.shiftZPow e n x)) =
      ((ε ^ n : ℤˣ) : ℤ) •
        LaurentSpecialization.mk ε (LaurentTriangulatedK0.ofTriangulatedK0 e x) := by
  rw [← LaurentTriangulatedK0.T_smul, laurentTriangulatedK0_shiftSign_specialization]

/-- Object-class specialization identity: specializing `T n • [X]` at `ε : ℤˣ` yields
`(ε ^ n) • mk ε [X]`. -/
theorem laurentTriangulatedK0_shiftSign_specialization_of (ε : ℤˣ) (n : ℤ) (X : C) :
    LaurentSpecialization.mk ε ((T n : LaurentPolynomial ℤ) • LaurentTriangulatedK0.of e X) =
      ((ε ^ n : ℤˣ) : ℤ) • LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e X) := by
  rw [← LaurentTriangulatedK0.ofTriangulatedK0_of,
    laurentTriangulatedK0_shiftSign_specialization]

/-- At `ε = 1`, multiplication by any power `T n` acts trivially on specialized graded triangulated
`K₀`. -/
theorem laurentTriangulatedK0_specialization_one_T_smul (n : ℤ)
    (x : LaurentTriangulatedK0 C e) :
    LaurentSpecialization.mk (1 : ℤˣ) ((T n : LaurentPolynomial ℤ) • x) =
      LaurentSpecialization.mk (1 : ℤˣ) x := by
  rw [laurentTriangulatedK0_mk_T_smul, one_zpow, Units.val_one, one_zsmul]

/-- At `ε = -1`, multiplication by `T n` acts on specialized graded triangulated `K₀` by the
alternating sign `(-1) ^ n`. -/
theorem laurentTriangulatedK0_specialization_neg_one_T_smul (n : ℤ)
    (x : LaurentTriangulatedK0 C e) :
    LaurentSpecialization.mk (-1 : ℤˣ) ((T n : LaurentPolynomial ℤ) • x) =
      (n.negOnePow : ℤ) • LaurentSpecialization.mk (-1 : ℤˣ) x := by
  rw [laurentTriangulatedK0_mk_T_smul, neg_one_units_zpow_val]

/-- At `ε = 1`, the grading shift `e.functor` fixes object classes in specialized graded
triangulated `K₀`. -/
theorem laurentTriangulatedK0_specialization_one_shift (X : C) :
    LaurentSpecialization.mk (1 : ℤˣ) (LaurentTriangulatedK0.of e (e.functor.obj X)) =
      LaurentSpecialization.mk (1 : ℤˣ) (LaurentTriangulatedK0.of e X) := by
  rw [LaurentTriangulatedK0.mk_of_shift_functor_obj, Units.val_one, one_zsmul]

/-- At `ε = -1`, the grading shift `e.functor` negates object classes in specialized graded
triangulated `K₀`. -/
theorem laurentTriangulatedK0_specialization_neg_one_shift (X : C) :
    LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of e (e.functor.obj X)) =
      -LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of e X) := by
  rw [LaurentTriangulatedK0.mk_of_shift_functor_obj, Units.val_neg, Units.val_one, neg_one_zsmul]

/-- Under specialization at `ε : ℤˣ`, the inverse grading shift `e.inverse` acts by `ε⁻¹`. -/
theorem laurentTriangulatedK0_specialization_mk_of_inverse_obj (ε : ℤˣ) (X : C) :
    LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e (e.inverse.obj X)) =
      ((ε⁻¹ : ℤˣ) : ℤ) • LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e X) := by
  rw [← LaurentTriangulatedK0.T_neg_one_smul_of, laurentTriangulatedK0_shiftSign_specialization_of,
    zpow_neg_one]

/-- **Extensionality for `ℤ`-linear maps out of specialized graded triangulated `K₀`.**
Two `ℤ`-linear maps out of `LaurentSpecialization ε (LaurentTriangulatedK0 C e)` agree whenever
they agree on the specialized classes of all objects of `C`. -/
theorem laurentTriangulatedK0_specialization_hom_ext {A : Type*} [AddCommGroup A]
    (ε : ℤˣ) {f g : LaurentSpecialization ε (LaurentTriangulatedK0 C e) →ₗ[ℤ] A}
    (h : ∀ X : C,
      f (LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e X)) =
        g (LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e X))) :
    f = g := by
  apply LaurentSpecialization.hom_ext
  intro x
  obtain ⟨z, rfl⟩ := (LaurentTriangulatedK0.ofTriangulatedK0 e).surjective x
  have hadd :
      (f.toAddMonoidHom.comp
          ((LaurentSpecialization.mk ε).toAddMonoidHom.comp
            (LaurentTriangulatedK0.ofTriangulatedK0 e).toAddMonoidHom)) =
        (g.toAddMonoidHom.comp
          ((LaurentSpecialization.mk ε).toAddMonoidHom.comp
            (LaurentTriangulatedK0.ofTriangulatedK0 e).toAddMonoidHom)) :=
    TriangulatedK0.hom_ext fun X => by
      simpa [AddMonoidHom.comp_apply, LaurentTriangulatedK0.ofTriangulatedK0_of] using h X
  exact DFunLike.congr_fun hadd z

/-- When the grading shift `e` is isomorphic to the triangulated suspension `shiftFunctor C 1`,
every specialized class at `ε = 1` is `2`-torsion. -/
theorem laurentTriangulatedK0_two_smul_mk_one_of_iso_shiftFunctor
    (h : e.functor ≅ shiftFunctor C (1 : ℤ)) (x : LaurentTriangulatedK0 C e) :
    (2 : ℤ) • LaurentSpecialization.mk (1 : ℤˣ) x = 0 := by
  have hneg :
      LaurentSpecialization.mk (1 : ℤˣ) x = -LaurentSpecialization.mk (1 : ℤˣ) x := by
    calc
      LaurentSpecialization.mk (1 : ℤˣ) x
          = LaurentSpecialization.mk (1 : ℤˣ) ((T 1 : LaurentPolynomial ℤ) • x) :=
            (laurentTriangulatedK0_specialization_one_T_smul e 1 x).symm
      _ = LaurentSpecialization.mk (1 : ℤˣ) (-x) := by
            rw [LaurentTriangulatedK0.T_one_smul_of_iso_shiftFunctor e h]
      _ = -LaurentSpecialization.mk (1 : ℤˣ) x := map_neg _ _
  calc
    (2 : ℤ) • LaurentSpecialization.mk (1 : ℤˣ) x
        = LaurentSpecialization.mk (1 : ℤˣ) x + LaurentSpecialization.mk (1 : ℤˣ) x :=
          two_zsmul _
    _ = LaurentSpecialization.mk (1 : ℤˣ) x + (-LaurentSpecialization.mk (1 : ℤˣ) x) := by
          nth_rw 2 [hneg]
    _ = 0 := add_neg_cancel _

/-- **Canonical `ℤ`-linear equivalence at `T = -1` when the grading shift is the suspension.**
When `e.functor ≅ shiftFunctor C 1`, the Laurent variable `T` acts by `-1` on
`LaurentTriangulatedK0 C e`, so specializing at `ε = -1` loses no information and identifies
`LaurentSpecialization (-1) (LaurentTriangulatedK0 C e)` canonically with `TriangulatedK0 C`. -/
noncomputable def laurentTriangulatedK0NegOneEquiv
    (h : e.functor ≅ shiftFunctor C (1 : ℤ)) :
    LaurentSpecialization (-1 : ℤˣ) (LaurentTriangulatedK0 C e) ≃ₗ[ℤ] TriangulatedK0 C :=
  LinearEquiv.ofLinearMap
    (LaurentSpecialization.lift (-1 : ℤˣ)
      (LaurentTriangulatedK0.ofTriangulatedK0 e).symm.toAddMonoidHom.toIntLinearMap fun x => by
        rw [LaurentTriangulatedK0.T_one_smul_of_iso_shiftFunctor e h]
        simp)
    (((LaurentSpecialization.mk (-1 : ℤˣ)).toAddMonoidHom.comp
      (LaurentTriangulatedK0.ofTriangulatedK0 e).toAddMonoidHom).toIntLinearMap)
    (by
      ext y
      simp)
    (by
      apply LaurentSpecialization.hom_ext
      intro x
      simp)

/-- Unfolding the forward map of `laurentTriangulatedK0NegOneEquiv` on a specialized
`ofTriangulatedK0` class. -/
@[simp]
theorem laurentTriangulatedK0NegOneEquiv_mk_ofTriangulatedK0
    (h : e.functor ≅ shiftFunctor C (1 : ℤ)) (x : TriangulatedK0 C) :
    laurentTriangulatedK0NegOneEquiv e h
        (LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.ofTriangulatedK0 e x)) = x := by
  simp [laurentTriangulatedK0NegOneEquiv]

/-- Unfolding the forward map of `laurentTriangulatedK0NegOneEquiv` on a specialized object
class. -/
@[simp]
theorem laurentTriangulatedK0NegOneEquiv_mk_of
    (h : e.functor ≅ shiftFunctor C (1 : ℤ)) (X : C) :
    laurentTriangulatedK0NegOneEquiv e h
        (LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of e X)) =
      TriangulatedK0.of X := by
  rw [← LaurentTriangulatedK0.ofTriangulatedK0_of,
    laurentTriangulatedK0NegOneEquiv_mk_ofTriangulatedK0]

/-- Unfolding the inverse of `laurentTriangulatedK0NegOneEquiv`. -/
@[simp]
theorem laurentTriangulatedK0NegOneEquiv_symm_apply
    (h : e.functor ≅ shiftFunctor C (1 : ℤ)) (x : TriangulatedK0 C) :
    (laurentTriangulatedK0NegOneEquiv e h).symm x =
      LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.ofTriangulatedK0 e x) := by
  simp [laurentTriangulatedK0NegOneEquiv]

/-- Unfolding the inverse of `laurentTriangulatedK0NegOneEquiv` on an object class. -/
theorem laurentTriangulatedK0NegOneEquiv_symm_of
    (h : e.functor ≅ shiftFunctor C (1 : ℤ)) (X : C) :
    (laurentTriangulatedK0NegOneEquiv e h).symm (TriangulatedK0.of X) =
      LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of e X) := by
  rw [laurentTriangulatedK0NegOneEquiv_symm_apply, LaurentTriangulatedK0.ofTriangulatedK0_of]

end TriangulatedSpecialization

section ForgetGradingNaturality

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w'} D]
  {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [EssentiallySmall.{w''} K]

/-- Forgetting the grading is invariant under multiplication by `T n` at `ε = 1`. -/
theorem laurentTriangulatedK0_forgetGrading_mk_T_smul
    (e : C ≌ C) [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]
    {F : C ⥤ D} [Functor.CommShift F ℤ] [F.IsTriangulated] (comm : e.functor ⋙ F ≅ F)
    (n : ℤ) (x : LaurentTriangulatedK0 C e) :
    LaurentTriangulatedK0.forgetGrading comm
        (LaurentSpecialization.mk (1 : ℤˣ) ((T n : LaurentPolynomial ℤ) • x)) =
      LaurentTriangulatedK0.forgetGrading comm (LaurentSpecialization.mk (1 : ℤˣ) x) := by
  rw [laurentTriangulatedK0_specialization_one_T_smul]

/-- Forgetting the grading does not depend on the choice of commutation isomorphism
`e.functor ⋙ F ≅ F`. -/
theorem laurentTriangulatedK0_forgetGrading_congr
    (e : C ≌ C) [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]
    {F : C ⥤ D} [Functor.CommShift F ℤ] [F.IsTriangulated] (comm comm' : e.functor ⋙ F ≅ F) :
    LaurentTriangulatedK0.forgetGrading comm = LaurentTriangulatedK0.forgetGrading comm' :=
  laurentTriangulatedK0_specialization_hom_ext e (1 : ℤˣ) fun X => by
    simp

/-- **Naturality of `LaurentTriangulatedK0.forgetGrading` with `LaurentTriangulatedK0.map`.**
Precomposing a forgetful functor `G : D ⥤ K` with a shift-commuting triangulated functor
`F : C ⥤ D` intertwines `LaurentSpecialization.map 1 (LaurentTriangulatedK0.map commFG)` with
`LaurentTriangulatedK0.forgetGrading`. -/
theorem laurentTriangulatedK0_forgetGrading_comp_map
    (e : C ≌ C) [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]
    {e' : D ≌ D} [Functor.CommShift e'.functor ℤ] [e'.functor.IsTriangulated]
    {F : C ⥤ D} [Functor.CommShift F ℤ] [F.IsTriangulated]
    {G : D ⥤ K} [Functor.CommShift G ℤ] [G.IsTriangulated]
    (commFG : e.functor ⋙ F ≅ F ⋙ e'.functor) (commG : e'.functor ⋙ G ≅ G)
    (commComp : e.functor ⋙ (F ⋙ G) ≅ F ⋙ G) :
    (LaurentTriangulatedK0.forgetGrading commG).comp
        (LaurentSpecialization.map (1 : ℤˣ) (LaurentTriangulatedK0.map commFG)) =
      LaurentTriangulatedK0.forgetGrading commComp :=
  laurentTriangulatedK0_specialization_hom_ext e (1 : ℤˣ) fun X => by
    simp [LaurentSpecialization.map_mk]

/-- Pointwise evaluation of `laurentTriangulatedK0_forgetGrading_comp_map` on specialized
classes. -/
theorem laurentTriangulatedK0_forgetGrading_map_mk
    (e : C ≌ C) [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]
    {e' : D ≌ D} [Functor.CommShift e'.functor ℤ] [e'.functor.IsTriangulated]
    {F : C ⥤ D} [Functor.CommShift F ℤ] [F.IsTriangulated]
    {G : D ⥤ K} [Functor.CommShift G ℤ] [G.IsTriangulated]
    (commFG : e.functor ⋙ F ≅ F ⋙ e'.functor) (commG : e'.functor ⋙ G ≅ G)
    (commComp : e.functor ⋙ (F ⋙ G) ≅ F ⋙ G) (x : LaurentTriangulatedK0 C e) :
    LaurentTriangulatedK0.forgetGrading commG
        (LaurentSpecialization.mk (1 : ℤˣ) (LaurentTriangulatedK0.map commFG x)) =
      LaurentTriangulatedK0.forgetGrading commComp (LaurentSpecialization.mk (1 : ℤˣ) x) := by
  have h := DFunLike.congr_fun
    (laurentTriangulatedK0_forgetGrading_comp_map e commFG commG commComp)
    (LaurentSpecialization.mk (1 : ℤˣ) x)
  simpa [LaurentSpecialization.map_mk] using h

end ForgetGradingNaturality

/-! ### Section 2: Bounded distinguished-triangle towers and octahedral identities in
`LaurentTriangulatedK0` -/

section BoundedTriangleAndOctahedron

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  (e : C ≌ C) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]

/-- **Bounded distinguished-triangle alternating-sum identity in graded triangulated `K₀`.**
Given objects `K : Fin (n + 1) → C` and resolution terms `P : Fin n → C` linked at each step
`i : Fin n` by a distinguished triangle `K (i + 1) ⟶ P i ⟶ K i ⟶ K (i + 1)⟦1⟧`, the class of
`K 0` in `LaurentTriangulatedK0 C e` equals the alternating sum of the classes of `P i` plus the
signed remainder `(-1)^n • [K n]`. -/
theorem laurentTriangulatedK0_boundedTriangle_altSum :
    ∀ {n : ℕ} (K : Fin (n + 1) → C) (P : Fin n → C) (T : Fin n → Triangle C),
      (∀ i : Fin n, T i ∈ distTriang C) →
      (∀ i : Fin n, (T i).obj₁ = K i.succ) →
      (∀ i : Fin n, (T i).obj₂ = P i) →
      (∀ i : Fin n, (T i).obj₃ = K i.castSucc) →
      LaurentTriangulatedK0.of e (K 0) =
        (∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • LaurentTriangulatedK0.of e (P i)) +
          ((-1 : ℤ) ^ n) • LaurentTriangulatedK0.of e (K (Fin.last n))
  | 0, K, P, T, _, _, _, _ => by
    simp
  | n + 1, K, P, T, hT, h1, h2, h3 => by
    have ih := laurentTriangulatedK0_boundedTriangle_altSum
      (fun j : Fin (n + 1) => K j.castSucc)
      (fun i : Fin n => P i.castSucc)
      (fun i : Fin n => T i.castSucc)
      (fun i => hT i.castSucc)
      (fun i => by rw [h1 i.castSucc, Fin.succ_castSucc])
      (fun i => h2 i.castSucc)
      (fun i => h3 i.castSucc)
    have hlast :
        LaurentTriangulatedK0.of e (P (Fin.last n)) =
          LaurentTriangulatedK0.of e (K (Fin.last (n + 1))) +
            LaurentTriangulatedK0.of e (K (Fin.last n).castSucc) := by
      have htri := LaurentTriangulatedK0.of_distTriang e (hT (Fin.last n))
      rw [h1 (Fin.last n), h2 (Fin.last n), h3 (Fin.last n)] at htri
      simpa [Fin.succ_last] using htri
    have hstep :
        LaurentTriangulatedK0.of e (K (Fin.last n).castSucc) =
          LaurentTriangulatedK0.of e (P (Fin.last n)) -
            LaurentTriangulatedK0.of e (K (Fin.last (n + 1))) :=
      eq_sub_of_add_eq' hlast.symm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hzero : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [← hzero, ih, hstep, smul_sub, pow_succ]
    simp only [mul_neg, mul_one, neg_zsmul]
    abel

/-- Corollary of `laurentTriangulatedK0_boundedTriangle_altSum` when the terminal syzygy
`K (Fin.last n)` is a zero object. -/
theorem laurentTriangulatedK0_boundedTriangle_altSum_of_isZero {n : ℕ}
    (K : Fin (n + 1) → C) (P : Fin n → C) (T : Fin n → Triangle C)
    (hT : ∀ i : Fin n, T i ∈ distTriang C)
    (h1 : ∀ i : Fin n, (T i).obj₁ = K i.succ)
    (h2 : ∀ i : Fin n, (T i).obj₂ = P i)
    (h3 : ∀ i : Fin n, (T i).obj₃ = K i.castSucc)
    (hzero : IsZero (K (Fin.last n))) :
    LaurentTriangulatedK0.of e (K 0) =
      ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • LaurentTriangulatedK0.of e (P i) := by
  rw [laurentTriangulatedK0_boundedTriangle_altSum e K P T hT h1 h2 h3,
    LaurentTriangulatedK0.of_eq_zero_of_isZero e hzero, smul_zero, add_zero]

/-- **Bounded filtration-tower telescoping sum in graded triangulated `K₀`.**
Given objects `X : Fin (n + 1) → C` and graded pieces `G : Fin n → C` linked by distinguished
triangles `X i ⟶ X (i + 1) ⟶ G i ⟶ X i⟦1⟧`, we have `[X n] - [X 0] = ∑ i, [G i]`. -/
theorem laurentTriangulatedK0_filtrationTower_sum :
    ∀ {n : ℕ} (X : Fin (n + 1) → C) (G : Fin n → C) (T : Fin n → Triangle C),
      (∀ i : Fin n, T i ∈ distTriang C) →
      (∀ i : Fin n, (T i).obj₁ = X i.castSucc) →
      (∀ i : Fin n, (T i).obj₂ = X i.succ) →
      (∀ i : Fin n, (T i).obj₃ = G i) →
      LaurentTriangulatedK0.of e (X (Fin.last n)) =
        LaurentTriangulatedK0.of e (X 0) + ∑ i : Fin n, LaurentTriangulatedK0.of e (G i)
  | 0, X, G, T, _, _, _, _ => by
    simp
  | n + 1, X, G, T, hT, h1, h2, h3 => by
    have ih := laurentTriangulatedK0_filtrationTower_sum
      (fun j : Fin (n + 1) => X j.castSucc)
      (fun i : Fin n => G i.castSucc)
      (fun i : Fin n => T i.castSucc)
      (fun i => hT i.castSucc)
      (fun i => h1 i.castSucc)
      (fun i => by rw [h2 i.castSucc, Fin.succ_castSucc])
      (fun i => h3 i.castSucc)
    have hlast :
        LaurentTriangulatedK0.of e (X (Fin.last (n + 1))) =
          LaurentTriangulatedK0.of e (X (Fin.last n).castSucc) +
            LaurentTriangulatedK0.of e (G (Fin.last n)) := by
      have htri := LaurentTriangulatedK0.of_distTriang e (hT (Fin.last n))
      rw [h1 (Fin.last n), h2 (Fin.last n), h3 (Fin.last n)] at htri
      simpa [Fin.succ_last] using htri
    rw [Fin.sum_univ_castSucc, hlast, ih]
    have hzero : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [hzero]
    abel

/-- Specialization of `laurentTriangulatedK0_boundedTriangle_altSum` at any unit `ε : ℤˣ`. -/
theorem laurentTriangulatedK0_boundedTriangle_altSum_specialization (ε : ℤˣ) {n : ℕ}
    (K : Fin (n + 1) → C) (P : Fin n → C) (T : Fin n → Triangle C)
    (hT : ∀ i : Fin n, T i ∈ distTriang C)
    (h1 : ∀ i : Fin n, (T i).obj₁ = K i.succ)
    (h2 : ∀ i : Fin n, (T i).obj₂ = P i)
    (h3 : ∀ i : Fin n, (T i).obj₃ = K i.castSucc) :
    LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e (K 0)) =
      (∑ i : Fin n,
        ((-1 : ℤ) ^ (i : ℕ)) • LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e (P i))) +
        ((-1 : ℤ) ^ n) •
          LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e (K (Fin.last n))) := by
  rw [laurentTriangulatedK0_boundedTriangle_altSum e K P T hT h1 h2 h3, map_add, map_sum]
  simp only [map_zsmul]

section OctahedronIdentities

variable {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C} {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃}
  {comm : u₁₂ ≫ u₂₃ = u₁₃}
  {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C}
  {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C}
  {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C}

/-- **Octahedral cone additivity in `LaurentTriangulatedK0`.**
Given an `Octahedron` over `u₁₂ ≫ u₂₃ = u₁₃`, the class of the composite cone `Z₁₃` equals the
sum of the classes of `Z₁₂` and `Z₂₃`. -/
theorem laurentTriangulatedK0_octahedron_cone_add (oct : Octahedron comm h₁₂ h₂₃ h₁₃) :
    LaurentTriangulatedK0.of e Z₁₃ =
      LaurentTriangulatedK0.of e Z₁₂ + LaurentTriangulatedK0.of e Z₂₃ := by
  simpa using LaurentTriangulatedK0.of_distTriang e oct.mem

/-- **Octahedral alternating-sum identity in `LaurentTriangulatedK0`.**
For any `Octahedron` over `u₁₂ ≫ u₂₃ = u₁₃`, the cones satisfy
`[Z₁₂] - [Z₁₃] + [Z₂₃] = 0` and `[X₁] - [X₃] + [Z₁₂] + [Z₂₃] = 0`. -/
theorem laurentTriangulatedK0_octahedron_altSum (oct : Octahedron comm h₁₂ h₂₃ h₁₃) :
    LaurentTriangulatedK0.of e Z₁₂ - LaurentTriangulatedK0.of e Z₁₃ +
        LaurentTriangulatedK0.of e Z₂₃ = 0 ∧
      LaurentTriangulatedK0.of e X₁ - LaurentTriangulatedK0.of e X₃ +
        LaurentTriangulatedK0.of e Z₁₂ + LaurentTriangulatedK0.of e Z₂₃ = 0 := by
  have hcone := laurentTriangulatedK0_octahedron_cone_add e oct
  have htri₁₃ : LaurentTriangulatedK0.of e X₃ =
      LaurentTriangulatedK0.of e X₁ + LaurentTriangulatedK0.of e Z₁₃ := by
    simpa using LaurentTriangulatedK0.of_distTriang e h₁₃
  constructor
  · rw [hcone]
    abel
  · rw [htri₁₃, hcone]
    abel

/-- Cone additivity for any composable pair in a triangulated category (`[IsTriangulated C]`),
deduced directly via `CategoryTheory.Triangulated.someOctahedron`. -/
theorem laurentTriangulatedK0_cone_add_of_isTriangulated [IsTriangulated C]
    (comm : u₁₂ ≫ u₂₃ = u₁₃) (h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C)
    (h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C)
    (h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C) :
    LaurentTriangulatedK0.of e Z₁₃ =
      LaurentTriangulatedK0.of e Z₁₂ + LaurentTriangulatedK0.of e Z₂₃ :=
  laurentTriangulatedK0_octahedron_cone_add e (someOctahedron comm h₁₂ h₂₃ h₁₃)

/-- Octahedral cone additivity after specialization at an arbitrary unit `ε : ℤˣ`. -/
theorem laurentTriangulatedK0_octahedron_specialization (ε : ℤˣ)
    (oct : Octahedron comm h₁₂ h₂₃ h₁₃) :
    LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e Z₁₃) =
      LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e Z₁₂) +
        LaurentSpecialization.mk ε (LaurentTriangulatedK0.of e Z₂₃) := by
  rw [laurentTriangulatedK0_octahedron_cone_add e oct, map_add]

/-- At `ε = 1`, the shifted composite cone in an `Octahedron` equals the unshifted sum of the
specialized component cones. -/
theorem laurentTriangulatedK0_octahedron_specialization_one_shift
    (oct : Octahedron comm h₁₂ h₂₃ h₁₃) :
    LaurentSpecialization.mk (1 : ℤˣ) (LaurentTriangulatedK0.of e (e.functor.obj Z₁₃)) =
      LaurentSpecialization.mk (1 : ℤˣ) (LaurentTriangulatedK0.of e Z₁₂) +
        LaurentSpecialization.mk (1 : ℤˣ) (LaurentTriangulatedK0.of e Z₂₃) := by
  rw [laurentTriangulatedK0_specialization_one_shift,
    laurentTriangulatedK0_octahedron_specialization e 1 oct]

/-- At `ε = -1`, the shifted composite cone in an `Octahedron` equals the negation of the sum of
the specialized component cones. -/
theorem laurentTriangulatedK0_octahedron_specialization_neg_one_shift
    (oct : Octahedron comm h₁₂ h₂₃ h₁₃) :
    LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of e (e.functor.obj Z₁₃)) =
      -(LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of e Z₁₂) +
        LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of e Z₂₃)) := by
  rw [laurentTriangulatedK0_specialization_neg_one_shift,
    laurentTriangulatedK0_octahedron_specialization e (-1) oct]

end OctahedronIdentities

end BoundedTriangleAndOctahedron

/-! ### Section 3: `GradedExactStructure.toUngraded`, `ofExactK0`, and shift-invariance under
forgetting grading -/

section GradedExactToUngraded

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]

section AmbientForgetGrading

variable [EssentiallySmall.{w} C] (E : GradedExactStructure C)
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  [EssentiallySmall.{w'} D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]

/-- Specializing `T n • x` at `ε : ℤˣ` in graded exact `K₀` multiplies the specialized class by
`ε ^ n`. -/
theorem gradedExact_mk_T_smul (ε : ℤˣ) (n : ℤ) (x : LaurentK0 E) :
    LaurentSpecialization.mk ε ((T n : LaurentPolynomial ℤ) • x) =
      ((ε ^ n : ℤˣ) : ℤ) • LaurentSpecialization.mk ε x := by
  rw [map_smul, LaurentSpecialization.mk_smul, laurentEval_T]

/-- At `ε = 1`, multiplication by `T n` is invisible in specialized graded exact `K₀`. -/
theorem gradedExact_mk_one_T_smul (n : ℤ) (x : LaurentK0 E) :
    LaurentSpecialization.mk (1 : ℤˣ) ((T n : LaurentPolynomial ℤ) • x) =
      LaurentSpecialization.mk (1 : ℤˣ) x := by
  rw [gradedExact_mk_T_smul, one_zpow, Units.val_one, one_zsmul]

/-- At `ε = -1`, multiplication by `T n` acts by `(-1) ^ n` on specialized graded exact `K₀`. -/
theorem gradedExact_mk_neg_one_T_smul (n : ℤ) (x : LaurentK0 E) :
    LaurentSpecialization.mk (-1 : ℤˣ) ((T n : LaurentPolynomial ℤ) • x) =
      (n.negOnePow : ℤ) • LaurentSpecialization.mk (-1 : ℤˣ) x := by
  rw [gradedExact_mk_T_smul, neg_one_units_zpow_val]

/-- Forgetting the grading of a `T n`-shifted graded exact `K₀` class at `T = 1` agrees with
forgetting the grading of the unshifted class. -/
theorem gradedExact_forgetGrading_mk_T_smul (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) (n : ℤ) (x : LaurentK0 E) :
    LaurentK0.forgetGrading hF comm
        (LaurentSpecialization.mk (1 : ℤˣ) ((T n : LaurentPolynomial ℤ) • x)) =
      LaurentK0.forgetGrading hF comm (LaurentSpecialization.mk (1 : ℤˣ) x) := by
  rw [gradedExact_mk_one_T_smul]

/-- Forgetting the grading sends a shifted object class `[X{1}]` to `[F X]`. -/
theorem gradedExact_forgetGrading_mk_of_shift (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) (X : C) :
    LaurentK0.forgetGrading hF comm
        (LaurentSpecialization.mk (1 : ℤˣ) (LaurentK0.of E (E.shift.functor.obj X))) =
      ExactK0.of (F.obj X) := by
  rw [← LaurentK0.T_one_smul_of, gradedExact_forgetGrading_mk_T_smul,
    LaurentK0.forgetGrading_mk_of]

/-- Forgetting the grading sends an inversely shifted object class `[X{-1}]` to `[F X]`. -/
theorem gradedExact_forgetGrading_mk_of_inverse (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) (X : C) :
    LaurentK0.forgetGrading hF comm
        (LaurentSpecialization.mk (1 : ℤˣ) (LaurentK0.of E (E.shift.inverse.obj X))) =
      ExactK0.of (F.obj X) := by
  rw [← LaurentK0.T_neg_one_smul_of, gradedExact_forgetGrading_mk_T_smul,
    LaurentK0.forgetGrading_mk_of]

end AmbientForgetGrading

section FullSubcategoryTransport

variable [LocallySmall.{w} C] (E : GradedExactStructure C) (R : ObjectProperty C)
  [ObjectProperty.EssentiallySmall.{w} R] [R.ContainsZero] [R.IsClosedUnderBinaryProducts]
  (hR : E.toExactStructure.IsExtensionClosed R) (hRshift : R.inverseImage E.shift.functor = R)

/-- Transporting an object class from `ExactK0 (E.toExactStructure.fullSubcategory R hR)` via
`toUngraded.symm` and `ofExactK0` produces the graded object class in
`LaurentK0 (E.fullSubcategory R hR hRshift)`. -/
theorem gradedExact_ofExactK0_toUngraded_symm_of (X : R.FullSubcategory) :
    LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
        ((GradedExactStructure.toUngraded E R hR hRshift).symm (ExactK0.of X)) =
      LaurentK0.of (E.fullSubcategory R hR hRshift) X := by
  rw [GradedExactStructure.toUngraded_symm_of, LaurentK0.ofExactK0_exactK0_of]

/-- Transporting a graded object class back through `ofExactK0.symm` and `toUngraded` recovers
the ungraded object class in `ExactK0 (E.toExactStructure.fullSubcategory R hR)`. -/
theorem gradedExact_toUngraded_ofExactK0_symm_of (X : R.FullSubcategory) :
    GradedExactStructure.toUngraded E R hR hRshift
        ((LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)).symm
          (LaurentK0.of (E.fullSubcategory R hR hRshift) X)) =
      ExactK0.of X := by
  rw [← LaurentK0.ofExactK0_exactK0_of, AddEquiv.symm_apply_apply,
    GradedExactStructure.toUngraded_of]

/-- Compatibility between `T n`-scaling on `LaurentK0 (E.fullSubcategory R hR hRshift)` and
`shiftZPow n` after transporting along `toUngraded.symm`. -/
theorem gradedExact_T_smul_ofExactK0_toUngraded_symm (n : ℤ)
    (x : ExactK0 (E.toExactStructure.fullSubcategory R hR)) :
    (T n : LaurentPolynomial ℤ) •
        LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
          ((GradedExactStructure.toUngraded E R hR hRshift).symm x) =
      LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
        ((E.fullSubcategory R hR hRshift).shiftZPow n
          ((GradedExactStructure.toUngraded E R hR hRshift).symm x)) :=
  LaurentK0.T_smul (E.fullSubcategory R hR hRshift) n _

/-- Specialization of a `toUngraded`-transported `shiftZPow` class at any unit `ε : ℤˣ`. -/
theorem gradedExact_mk_ofExactK0_shiftZPow_toUngraded_symm (ε : ℤˣ) (n : ℤ)
    (x : ExactK0 (E.toExactStructure.fullSubcategory R hR)) :
    LaurentSpecialization.mk ε
        (LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
          ((E.fullSubcategory R hR hRshift).shiftZPow n
            ((GradedExactStructure.toUngraded E R hR hRshift).symm x))) =
      ((ε ^ n : ℤˣ) : ℤ) •
        LaurentSpecialization.mk ε
          (LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
            ((GradedExactStructure.toUngraded E R hR hRshift).symm x)) :=
  LaurentK0.mk_ofExactK0_shiftZPow ε n _

/-- Specialization at `ε = 1` kills `shiftZPow n` on `toUngraded`-transported classes. -/
theorem gradedExact_mk_one_ofExactK0_shiftZPow_toUngraded_symm (n : ℤ)
    (x : ExactK0 (E.toExactStructure.fullSubcategory R hR)) :
    LaurentSpecialization.mk (1 : ℤˣ)
        (LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
          ((E.fullSubcategory R hR hRshift).shiftZPow n
            ((GradedExactStructure.toUngraded E R hR hRshift).symm x))) =
      LaurentSpecialization.mk (1 : ℤˣ)
        (LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
          ((GradedExactStructure.toUngraded E R hR hRshift).symm x)) := by
  rw [gradedExact_mk_ofExactK0_shiftZPow_toUngraded_symm, one_zpow, Units.val_one, one_zsmul]

/-- Specialization at `ε = -1` twists `shiftZPow n` on `toUngraded`-transported classes by
`(-1) ^ n`. -/
theorem gradedExact_mk_neg_one_ofExactK0_shiftZPow_toUngraded_symm (n : ℤ)
    (x : ExactK0 (E.toExactStructure.fullSubcategory R hR)) :
    LaurentSpecialization.mk (-1 : ℤˣ)
        (LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
          ((E.fullSubcategory R hR hRshift).shiftZPow n
            ((GradedExactStructure.toUngraded E R hR hRshift).symm x))) =
      (n.negOnePow : ℤ) •
        LaurentSpecialization.mk (-1 : ℤˣ)
          (LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
            ((GradedExactStructure.toUngraded E R hR hRshift).symm x)) := by
  rw [gradedExact_mk_ofExactK0_shiftZPow_toUngraded_symm, neg_one_units_zpow_val]

/-- Specialization of a `T n`-shifted alternating Euler class of a finite `R`-resolution agrees
with the `ε ^ n`-scaled `toUngraded`-transported Euler class. -/
theorem gradedExact_toUngraded_eulerClass_mk_specialization (ε : ℤˣ) (n : ℤ) {X : C}
    (r : E.toExactStructure.FiniteResolution R X) :
    LaurentSpecialization.mk ε
        ((T n : LaurentPolynomial ℤ) •
          r.foldAlternating fun Z hZ => LaurentK0.of (E.fullSubcategory R hR hRshift) ⟨Z, hZ⟩) =
      ((ε ^ n : ℤˣ) : ℤ) •
        LaurentSpecialization.mk ε
          (LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
            ((GradedExactStructure.toUngraded E R hR hRshift).symm
              (r.eulerClassFullSubcategory hR))) := by
  rw [← GradedExactStructure.ofExactK0_toUngraded_symm_eulerClassFullSubcategory E R hR hRshift r,
    gradedExact_mk_T_smul]

/-- **Shift-invariance of forgetting grading across `GradedExactStructure.toUngraded`.**
Transporting an ungraded class `x ∈ ExactK0 (E.toExactStructure.fullSubcategory R hR)` via
`toUngraded.symm` and `ofExactK0`, scaling by any Laurent shift `T n`, specializing at `T = 1`,
and applying `LaurentK0.forgetGrading` recovers the ungraded functorial image of `x`, independent
of `n`. -/
theorem gradedExact_toUngraded_shiftInvariance_simp
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] [LocallySmall.{w'} D]
    {E' : ExactStructure D} {Q : ObjectProperty D} [ObjectProperty.EssentiallySmall.{w'} Q]
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] (hQ : E'.IsExtensionClosed Q)
    {F : C ⥤ D} [F.Additive] (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) (hRQ : ∀ Y : R.FullSubcategory, Q (F.obj Y.obj))
    (n : ℤ) (x : ExactK0 (E.toExactStructure.fullSubcategory R hR)) :
    LaurentK0.forgetGrading
        (E.isConflationExact_lift R hR hRshift hRQ hQ hF)
        (E.liftCommShift R hR hRshift hRQ comm)
        (LaurentSpecialization.mk (1 : ℤˣ)
          ((T n : LaurentPolynomial ℤ) •
            LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
              ((GradedExactStructure.toUngraded E R hR hRshift).symm x))) =
      ExactK0.map (Q.lift (R.ι ⋙ F) hRQ)
        (E.toExactStructure.isConflationExact_lift hR hQ F hF hRQ) x := by
  rw [gradedExact_forgetGrading_mk_T_smul, LaurentK0.forgetGrading_mk_ofExactK0]
  induction x using ExactK0.induction_on with
  | zero => simp
  | of Y =>
    rw [GradedExactStructure.toUngraded_symm_of, ExactK0.map_of, ExactK0.map_of]
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

/-- Equivalent `shiftZPow` form of `gradedExact_toUngraded_shiftInvariance_simp`. -/
theorem gradedExact_toUngraded_shiftZPow_forgetGrading_simp
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] [LocallySmall.{w'} D]
    {E' : ExactStructure D} {Q : ObjectProperty D} [ObjectProperty.EssentiallySmall.{w'} Q]
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] (hQ : E'.IsExtensionClosed Q)
    {F : C ⥤ D} [F.Additive] (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) (hRQ : ∀ Y : R.FullSubcategory, Q (F.obj Y.obj))
    (n : ℤ) (x : ExactK0 (E.toExactStructure.fullSubcategory R hR)) :
    LaurentK0.forgetGrading
        (E.isConflationExact_lift R hR hRshift hRQ hQ hF)
        (E.liftCommShift R hR hRshift hRQ comm)
        (LaurentSpecialization.mk (1 : ℤˣ)
          (LaurentK0.ofExactK0 (E.fullSubcategory R hR hRshift)
            ((E.fullSubcategory R hR hRshift).shiftZPow n
              ((GradedExactStructure.toUngraded E R hR hRshift).symm x)))) =
      ExactK0.map (Q.lift (R.ι ⋙ F) hRQ)
        (E.toExactStructure.isConflationExact_lift hR hQ F hF hRQ) x := by
  rw [← LaurentK0.T_smul,
    gradedExact_toUngraded_shiftInvariance_simp E R hR hRshift hQ hF comm hRQ]

end FullSubcategoryTransport

end GradedExactToUngraded

/-! ### Section 4: `laurentResolutionEquiv`, `forgetGrading_foldAlternating`, and functoriality -/

section ResolvingInterop

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] [EssentiallySmall.{w} C]
  (E : GradedExactStructure C) (P : ObjectProperty C)
  [E.toExactStructure.IsResolving P]

local instance instEssentiallySmallResolving : ObjectProperty.EssentiallySmall.{w} P :=
  ObjectProperty.EssentiallySmall.of_le (Q := ⊤) le_top

local notation "hP" =>
  (ExactStructure.IsResolving.isExtensionClosed (E := E.toExactStructure) (P := P))

variable (hshift : P.inverseImage E.shift.functor = P)

/-- **Compatibility of `laurentResolutionEquiv` with `toUngraded` and the ungraded resolution
equivalence.** Transporting along `toUngraded.symm` and `ofExactK0` intertwines
`ExactStructure.IsResolving.resolutionEquiv` with `laurentResolutionEquiv`. -/
theorem laurentResolutionEquiv_ofExactK0_toUngraded_symm
    (x : ExactK0 (E.toExactStructure.fullSubcategory P hP)) :
    GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift
        (LaurentK0.ofExactK0 (E.fullSubcategory P hP hshift)
          ((GradedExactStructure.toUngraded E P hP hshift).symm x)) =
      LaurentK0.ofExactK0 E (ExactStructure.IsResolving.resolutionEquiv E.toExactStructure P x)
        := by
  induction x using ExactK0.induction_on with
  | zero => simp
  | of Y =>
    rw [gradedExact_ofExactK0_toUngraded_symm_of,
      GradedExactStructure.IsResolving.laurentResolutionEquiv_of,
      ExactStructure.IsResolving.resolutionEquiv_of, LaurentK0.ofExactK0_exactK0_of]
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

/-- Inverse transport between `laurentResolutionEquiv.symm` and the ungraded resolution
equivalence via `toUngraded`. -/
theorem toUngraded_ofExactK0_symm_laurentResolutionEquiv_symm
    (x : ExactK0 E.toExactStructure) :
    GradedExactStructure.toUngraded E P hP hshift
        ((LaurentK0.ofExactK0 (E.fullSubcategory P hP hshift)).symm
          ((GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift).symm
            (LaurentK0.ofExactK0 E x))) =
      (ExactStructure.IsResolving.resolutionEquiv E.toExactStructure P).symm x := by
  apply (ExactStructure.IsResolving.resolutionEquiv E.toExactStructure P).injective
  apply (LaurentK0.ofExactK0 E).injective
  rw [← laurentResolutionEquiv_ofExactK0_toUngraded_symm E P hshift,
    AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

/-- **Shift specialization of `foldAlternating` at any unit `ε : ℤˣ`.**
For any finite `P`-resolutions `r` of `X` and `s` of `X{1}`, specializing the alternating class
of `s` at `ε` multiplies the specialized alternating class of `r` by `ε`. -/
theorem foldAlternating_shift_specialization (ε : ℤˣ) {X : C}
    (r : E.toExactStructure.FiniteResolution P X)
    (s : E.toExactStructure.FiniteResolution P (E.shift.functor.obj X)) :
    LaurentSpecialization.mk ε
        (s.foldAlternating fun Z hZ => LaurentK0.of (E.fullSubcategory P hP hshift) ⟨Z, hZ⟩) =
      (ε : ℤ) •
        LaurentSpecialization.mk ε
          (r.foldAlternating fun Z hZ => LaurentK0.of (E.fullSubcategory P hP hshift) ⟨Z, hZ⟩) := by
  rw [GradedExactStructure.IsResolving.foldAlternating_shift_eq_T_one_smul E P hshift r s,
    gradedExact_mk_T_smul, zpow_one]

/-- At `ε = 1`, the specialized alternating class of a finite `P`-resolution is invariant under
shifting the resolved object. -/
theorem foldAlternating_shift_specialization_one {X : C}
    (r : E.toExactStructure.FiniteResolution P X)
    (s : E.toExactStructure.FiniteResolution P (E.shift.functor.obj X)) :
    LaurentSpecialization.mk (1 : ℤˣ)
        (s.foldAlternating fun Z hZ => LaurentK0.of (E.fullSubcategory P hP hshift) ⟨Z, hZ⟩) =
      LaurentSpecialization.mk (1 : ℤˣ)
        (r.foldAlternating fun Z hZ => LaurentK0.of (E.fullSubcategory P hP hshift) ⟨Z, hZ⟩) := by
  rw [foldAlternating_shift_specialization E P hshift 1 r s, Units.val_one, one_zsmul]

/-- At `ε = -1`, shifting the resolved object negates the specialized alternating class of a finite
`P`-resolution. -/
theorem foldAlternating_shift_specialization_neg_one {X : C}
    (r : E.toExactStructure.FiniteResolution P X)
    (s : E.toExactStructure.FiniteResolution P (E.shift.functor.obj X)) :
    LaurentSpecialization.mk (-1 : ℤˣ)
        (s.foldAlternating fun Z hZ => LaurentK0.of (E.fullSubcategory P hP hshift) ⟨Z, hZ⟩) =
      -LaurentSpecialization.mk (-1 : ℤˣ)
        (r.foldAlternating fun Z hZ => LaurentK0.of (E.fullSubcategory P hP hshift) ⟨Z, hZ⟩) := by
  rw [foldAlternating_shift_specialization E P hshift (-1) r s, Units.val_neg, Units.val_one,
    neg_one_zsmul]

section ForgetGradingResolving

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] [EssentiallySmall.{w'} D]
  {E' : ExactStructure D} {Q : ObjectProperty D} [E'.IsResolving Q]
  {F : C ⥤ D} [F.Additive] (hF : E.toExactStructure.IsConflationExact E' F)
  (comm : E.shift.functor ⋙ F ≅ F) (hPQ : ∀ Y : P.FullSubcategory, Q (F.obj Y.obj))

local instance instEssentiallySmallTargetResolving : ObjectProperty.EssentiallySmall.{w'} Q :=
  ObjectProperty.EssentiallySmall.of_le (Q := ⊤) le_top

local notation "hQ" =>
  (ExactStructure.IsResolving.isExtensionClosed (E := E') (P := Q))

/-- **Simplification of forgetting grading across `laurentResolutionEquiv` and the ungraded
resolution equivalence.** -/
theorem laurentResolutionEquiv_forgetGrading_ungraded_simp
    (x : LaurentK0 (E.fullSubcategory P hP hshift)) :
    ExactStructure.IsResolving.resolutionEquiv E' Q
        (LaurentK0.forgetGrading
          (E.isConflationExact_lift P hP hshift hPQ hQ hF)
          (E.liftCommShift P hP hshift hPQ comm)
          (LaurentSpecialization.mk (1 : ℤˣ) x)) =
      LaurentK0.forgetGrading hF comm
        (LaurentSpecialization.mk (1 : ℤˣ)
          (GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift x)) :=
  (GradedExactStructure.IsResolving.forgetGrading_laurentResolutionEquiv
    E P hshift hF comm hPQ x).symm

/-- Forgetting grading on the inverse graded resolution equivalence `laurentResolutionEquiv.symm`
commutes into `(ExactStructure.IsResolving.resolutionEquiv E' Q).symm` for arbitrary classes. -/
theorem laurentResolutionEquiv_symm_forgetGrading_ungraded_simp (x : LaurentK0 E) :
    LaurentK0.forgetGrading
        (E.isConflationExact_lift P hP hshift hPQ hQ hF)
        (E.liftCommShift P hP hshift hPQ comm)
        (LaurentSpecialization.mk (1 : ℤˣ)
          ((GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift).symm x)) =
      (ExactStructure.IsResolving.resolutionEquiv E' Q).symm
        (LaurentK0.forgetGrading hF comm (LaurentSpecialization.mk (1 : ℤˣ) x)) := by
  apply (ExactStructure.IsResolving.resolutionEquiv E' Q).injective
  rw [laurentResolutionEquiv_forgetGrading_ungraded_simp E P hshift hF comm hPQ,
    LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- On object classes, forgetting grading through `laurentResolutionEquiv.symm` produces the
ungraded resolution inverse `(resolutionEquiv E' Q).symm [F X]`. -/
theorem laurentResolutionEquiv_symm_forgetGrading_mk_of (X : C) :
    LaurentK0.forgetGrading
        (E.isConflationExact_lift P hP hshift hPQ hQ hF)
        (E.liftCommShift P hP hshift hPQ comm)
        (LaurentSpecialization.mk (1 : ℤˣ)
          ((GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift).symm
            (LaurentK0.of E X))) =
      (ExactStructure.IsResolving.resolutionEquiv E' Q).symm (ExactK0.of (F.obj X)) := by
  rw [laurentResolutionEquiv_symm_forgetGrading_ungraded_simp E P hshift hF comm hPQ,
    LaurentK0.forgetGrading_mk_of]

/-- Bridging `laurentResolutionEquiv.symm`, `forgetGrading_foldAlternating`, and
`resolutionEquiv.symm`: for any finite `P`-resolution `r` of `X`, forgetting the grading of its
graded alternating class yields `(resolutionEquiv E' Q).symm [F X]` and matches the Euler class
of the mapped resolution `r.map hF`. -/
theorem laurentResolutionEquiv_symm_forgetGrading_eq_map_eulerClass {X : C}
    (r : E.toExactStructure.FiniteResolution P X) :
    LaurentK0.forgetGrading
        (E.isConflationExact_lift P hP hshift hPQ hQ hF)
        (E.liftCommShift P hP hshift hPQ comm)
        (LaurentSpecialization.mk (1 : ℤˣ)
          (r.foldAlternating fun Z hZ => LaurentK0.of (E.fullSubcategory P hP hshift) ⟨Z, hZ⟩)) =
      (ExactStructure.IsResolving.resolutionEquiv E' Q).symm (ExactK0.of (F.obj X)) ∧
    (r.map hF fun Z hZ => hPQ ⟨Z, hZ⟩).eulerClassFullSubcategory hQ =
      (ExactStructure.IsResolving.resolutionEquiv E' Q).symm (ExactK0.of (F.obj X)) := by
  have hfg :
      LaurentK0.forgetGrading
          (E.isConflationExact_lift P hP hshift hPQ hQ hF)
          (E.liftCommShift P hP hshift hPQ comm)
          (LaurentSpecialization.mk (1 : ℤˣ)
            (r.foldAlternating fun Z hZ =>
              LaurentK0.of (E.fullSubcategory P hP hshift) ⟨Z, hZ⟩)) =
        (ExactStructure.IsResolving.resolutionEquiv E' Q).symm (ExactK0.of (F.obj X)) := by
    rw [← GradedExactStructure.IsResolving.laurentResolutionEquiv_symm_of E P hshift r,
      laurentResolutionEquiv_symm_forgetGrading_mk_of E P hshift hF comm hPQ X]
  refine ⟨hfg, ?_⟩
  rw [← GradedExactStructure.forgetGrading_foldAlternating E P hP hshift hQ hF comm hPQ r]
  exact hfg

end ForgetGradingResolving

section FunctorialityResolving

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] [EssentiallySmall.{w'} D]
  {E' : GradedExactStructure D} {Q : ObjectProperty D} [E'.toExactStructure.IsResolving Q]
  (hQshift : Q.inverseImage E'.shift.functor = Q)

local instance instEssentiallySmallTargetGradedResolving : ObjectProperty.EssentiallySmall.{w'} Q :=
  ObjectProperty.EssentiallySmall.of_le (Q := ⊤) le_top

local notation "hQ'" =>
  (ExactStructure.IsResolving.isExtensionClosed (E := E'.toExactStructure) (P := Q))

/-- **Naturality of `laurentResolutionEquiv` with `LaurentK0.map`.**
Any graded conflation-exact functor `F` mapping resolving `P` into resolving `Q` makes the
graded resolution square commute as `ℤ[T, T⁻¹]`-linear maps. -/
theorem laurentK0_map_comp_laurentResolutionEquiv {F : C ⥤ D} [F.Additive]
    (hF : GradedConflationExact E E' F) (hPQ : ∀ X : P.FullSubcategory, Q (F.obj X.obj)) :
    (LaurentK0.map hF).comp
        (GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift).toLinearMap =
      (GradedExactStructure.IsResolving.laurentResolutionEquiv E' Q hQshift).toLinearMap.comp
        (LaurentK0.map (hF.lift E P hP hQ' hshift hQshift hPQ)) := by
  apply LaurentK0.hom_ext
  intro X
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    GradedExactStructure.IsResolving.laurentResolutionEquiv_of, LaurentK0.map_of]
  rfl

/-- Naturality of `laurentResolutionEquiv.symm` with `LaurentK0.map`. -/
theorem laurentK0_map_comp_laurentResolutionEquiv_symm {F : C ⥤ D} [F.Additive]
    (hF : GradedConflationExact E E' F) (hPQ : ∀ X : P.FullSubcategory, Q (F.obj X.obj)) :
    (LaurentK0.map (hF.lift E P hP hQ' hshift hQshift hPQ)).comp
        (GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift).symm.toLinearMap =
      (GradedExactStructure.IsResolving.laurentResolutionEquiv E' Q hQshift).symm.toLinearMap.comp
        (LaurentK0.map hF) := by
  apply LaurentK0.hom_ext
  intro X
  apply (GradedExactStructure.IsResolving.laurentResolutionEquiv E' Q hQshift).injective
  have hnat := DFunLike.congr_fun
    (laurentK0_map_comp_laurentResolutionEquiv E P hshift hQshift hF hPQ)
    ((GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift).symm (LaurentK0.of E X))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hnat ⊢
  exact hnat.symm

include hshift hQshift in
/-- If a graded conflation-exact functor `F` carries resolving `P` essentially surjectively onto
resolving `Q`, then `LaurentK0.map hF : LaurentK0 E →ₗ[ℤ[T, T⁻¹]] LaurentK0 E'` is surjective. -/
theorem laurentK0_map_surjective_of_resolving_lift {F : C ⥤ D} [F.Additive]
    (hF : GradedConflationExact E E' F) (hPQ : ∀ X : P.FullSubcategory, Q (F.obj X.obj))
    (hQP : Q ≤ P.map F) :
    Function.Surjective (LaurentK0.map hF) := by
  intro y
  have hsurj :=
    LaurentK0.map_lift_surjective hP hQ' hshift hQshift hF hPQ hQP
  obtain ⟨z, hz⟩ := hsurj
    ((GradedExactStructure.IsResolving.laurentResolutionEquiv E' Q hQshift).symm y)
  refine ⟨GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift z, ?_⟩
  have hnat := DFunLike.congr_fun
    (laurentK0_map_comp_laurentResolutionEquiv E P hshift hQshift hF hPQ) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hz, LinearEquiv.apply_symm_apply] at hnat
  exact hnat

/-- **Naturality of `laurentResolutionEquiv` with `LaurentK0.mapEquiv`.**
A graded exact equivalence identifying `Q.inverseImage e.equiv.functor = P` intertwines
`laurentResolutionEquiv` with the restricted equivalence `e.congrFullSubcategory`. -/
theorem laurentK0_mapEquiv_comp_laurentResolutionEquiv (e : GradedExactEquiv E E')
    (h : Q.inverseImage e.equiv.functor = P) :
    (LaurentK0.mapEquiv e).toLinearMap.comp
        (GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift).toLinearMap =
      (GradedExactStructure.IsResolving.laurentResolutionEquiv E' Q hQshift).toLinearMap.comp
        (LaurentK0.mapEquiv (e.congrFullSubcategory hP hQ' hshift hQshift h)).toLinearMap := by
  apply LaurentK0.hom_ext
  intro X
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [GradedExactStructure.IsResolving.laurentResolutionEquiv_of, LaurentK0.mapEquiv_of,
    LaurentK0.mapEquiv_congrFullSubcategory_of,
    GradedExactStructure.IsResolving.laurentResolutionEquiv_of]
  rfl

/-- Inverse naturality of `laurentResolutionEquiv` with `(LaurentK0.mapEquiv e).symm`. -/
theorem laurentK0_mapEquiv_symm_comp_laurentResolutionEquiv (e : GradedExactEquiv E E')
    (h : Q.inverseImage e.equiv.functor = P) :
    (LaurentK0.mapEquiv e).symm.toLinearMap.comp
        (GradedExactStructure.IsResolving.laurentResolutionEquiv E' Q hQshift).toLinearMap =
      (GradedExactStructure.IsResolving.laurentResolutionEquiv E P hshift).toLinearMap.comp
        (LaurentK0.mapEquiv (e.congrFullSubcategory hP hQ' hshift hQshift h)).symm.toLinearMap := by
  apply LaurentK0.hom_ext
  intro Y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [GradedExactStructure.IsResolving.laurentResolutionEquiv_of, LaurentK0.mapEquiv_symm_of,
    LaurentK0.mapEquiv_congrFullSubcategory_symm_of,
    GradedExactStructure.IsResolving.laurentResolutionEquiv_of]
  rfl

end FunctorialityResolving

end ResolvingInterop

/-! ### Section 5: Concrete non-degenerate witnesses -/

section Witnesses

/-- **Concrete graded exact witness (positive and negative shift specialization).**
Instantiated on finite-dimensional graded `ℚ`-vector spaces
(`GradedVectorSpace.finiteExactStructure ℚ`) and the degree-`0` unit object `unitFinite ℚ`:
1. the graded class `[unitFinite ℚ]` is nonzero in `LaurentK0`;
2. its specialization at `T = 1` is invariant under the grading shift;
3. its specialization at `T = -1` is strictly changed by the grading shift. -/
theorem exists_gradedExact_laurentK0_shiftSign_witness :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : HasZeroObject C)
      (_ : HasBinaryBiproducts C) (_ : EssentiallySmall.{0} C)
      (E : GradedExactStructure C) (X : C),
      LaurentK0.of.{0} E X ≠ 0 ∧
      LaurentSpecialization.mk (1 : ℤˣ) (LaurentK0.of.{0} E (E.shift.functor.obj X)) =
        LaurentSpecialization.mk (1 : ℤˣ) (LaurentK0.of.{0} E X) ∧
      LaurentSpecialization.mk (-1 : ℤˣ) (LaurentK0.of.{0} E (E.shift.functor.obj X)) ≠
        LaurentSpecialization.mk (-1 : ℤˣ) (LaurentK0.of.{0} E X) := by
  refine ⟨(GradedVectorSpace.finite.{0} ℚ).FullSubcategory, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, GradedVectorSpace.finiteExactStructure.{0} ℚ,
    GradedVectorSpace.unitFinite.{0} ℚ, ?_, ?_, ?_⟩
  · intro hzero
    have h1 : GradedVectorSpace.laurentK0Equiv.{0} ℚ
        (LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure.{0} ℚ)
          (GradedVectorSpace.unitFinite.{0} ℚ)) = 0 := by
      rw [hzero, map_zero]
    rw [GradedVectorSpace.laurentK0Equiv_of, GradedVectorSpace.gradedDimension_unit] at h1
    exact one_ne_zero h1
  · rw [← LaurentK0.T_one_smul_of, gradedExact_mk_one_T_smul]
  · exact GradedVectorSpace.mk_neg_one_of_shift_unitFinite_ne.{0} ℚ

/-- **Concrete graded resolving-subcategory witness.**
Instantiated on `GradedVectorSpace.finiteExactStructure ℚ` with the shift-stable resolving
property `⊤`: the graded resolution equivalence `laurentResolutionEquiv` maps the nonzero class
of `unitFinite ℚ` to its nonzero ambient class. -/
theorem exists_gradedExact_resolving_laurentResolutionEquiv_witness :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : HasZeroObject C)
      (_ : HasBinaryBiproducts C) (_ : EssentiallySmall.{0} C)
      (E : GradedExactStructure C) (P : ObjectProperty C)
      (_ : E.toExactStructure.IsResolving P) (hshift : P.inverseImage E.shift.functor = P)
      (X : P.FullSubcategory),
      let _ : ObjectProperty.EssentiallySmall.{0} P :=
        ObjectProperty.EssentiallySmall.of_le.{0} (Q := ⊤) le_top
      GradedExactStructure.IsResolving.laurentResolutionEquiv.{0} E P hshift
          (LaurentK0.of.{0}
            (E.fullSubcategory P ExactStructure.IsResolving.isExtensionClosed hshift) X) =
        LaurentK0.of.{0} E X.obj ∧
      LaurentK0.of.{0} E X.obj ≠ 0 ∧
      LaurentK0.of.{0}
          (E.fullSubcategory P ExactStructure.IsResolving.isExtensionClosed hshift) X ≠ 0 := by
  let E := GradedVectorSpace.finiteExactStructure.{0} ℚ
  let P : ObjectProperty (GradedVectorSpace.finite.{0} ℚ).FullSubcategory := ⊤
  have hshift : P.inverseImage E.shift.functor = P := by
    ext X
    simp [P]
  let X : P.FullSubcategory := ⟨GradedVectorSpace.unitFinite.{0} ℚ, trivial⟩
  refine ⟨(GradedVectorSpace.finite.{0} ℚ).FullSubcategory, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, E, P, inferInstance, hshift, X, ?_, ?_, ?_⟩
  · exact GradedExactStructure.IsResolving.laurentResolutionEquiv_of.{0} E P hshift X
  · intro hzero
    have h1 : GradedVectorSpace.laurentK0Equiv.{0} ℚ
        (LaurentK0.of.{0} E (GradedVectorSpace.unitFinite.{0} ℚ)) = 0 := by
      rw [hzero, map_zero]
    rw [GradedVectorSpace.laurentK0Equiv_of, GradedVectorSpace.gradedDimension_unit] at h1
    exact one_ne_zero h1
  · intro hzero
    have hEq := GradedExactStructure.IsResolving.laurentResolutionEquiv_of.{0} E P hshift X
    rw [hzero, map_zero] at hEq
    have h1 : GradedVectorSpace.laurentK0Equiv.{0} ℚ
        (LaurentK0.of.{0} E (GradedVectorSpace.unitFinite.{0} ℚ)) = 0 := by
      rw [← hEq, map_zero]
    rw [GradedVectorSpace.laurentK0Equiv_of, GradedVectorSpace.gradedDimension_unit] at h1
    exact one_ne_zero h1

/-- **Concrete graded exact `forgetGrading` witness.**
Instantiated on the totalization functor `GradedVectorSpace.finiteTotal ℚ` from finite-dimensional
graded `ℚ`-vector spaces to `FGModuleCat ℚ`, witnessing shift invariance at `T = 1` with a
nonvanishing ungraded class. -/
theorem exists_gradedExact_forgetGrading_witness :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : HasZeroObject C)
      (_ : HasBinaryBiproducts C) (_ : EssentiallySmall.{0} C)
      (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : HasZeroObject D)
      (_ : HasBinaryBiproducts D) (_ : EssentiallySmall.{0} D)
      (E : GradedExactStructure C) (E' : ExactStructure D)
      (F : C ⥤ D) (_ : F.Additive)
      (hF : E.toExactStructure.IsConflationExact E' F)
      (comm : E.shift.functor ⋙ F ≅ F) (X : C),
      LaurentK0.forgetGrading hF comm
          (LaurentSpecialization.mk (1 : ℤˣ) (LaurentK0.of.{0} E (E.shift.functor.obj X))) =
        ExactK0.of.{0} (F.obj X) ∧
      ExactK0.of.{0} (E := E') (F.obj X) ≠ 0 := by
  refine ⟨(GradedVectorSpace.finite.{0} ℚ).FullSubcategory, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, FGModuleCat.{0} ℚ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, GradedVectorSpace.finiteExactStructure.{0} ℚ,
    ExactStructure.abelian (FGModuleCat.{0} ℚ), GradedVectorSpace.finiteTotal.{0} ℚ,
    inferInstance, GradedVectorSpace.isConflationExact_finiteTotal.{0} ℚ,
    GradedVectorSpace.finiteTotalCommShift.{0} ℚ, GradedVectorSpace.unitFinite.{0} ℚ, ?_, ?_⟩
  · exact gradedExact_forgetGrading_mk_of_shift _ _ _ _
  · intro hzero
    have hfin := GradedVectorSpace.finrank_forgetGrading.{0} ℚ
      (LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure.{0} ℚ)
        (GradedVectorSpace.unitFinite.{0} ℚ))
    rw [LaurentK0.forgetGrading_mk_of, hzero, map_zero, map_zero,
      GradedVectorSpace.laurentK0Equiv_of, GradedVectorSpace.gradedDimension_unit,
      map_one] at hfin
    exact zero_ne_one hfin

/-- **Concrete pretriangulated `LaurentTriangulatedK0` shift-sign witness.**
Instantiated on the bounded homotopy category `HomotopyCategory.Bounded (FGModuleCat ℚ)` with
grading shift given by the suspension `shiftEquiv _ 1`: the degree-`0` complex of `ℚ` has
nonzero class in `LaurentTriangulatedK0` and in its `T = -1` specialization (where shifting
strictly negates the class), while its `T = 1` specialization is `2`-torsion. -/
theorem exists_laurentTriangulatedK0_shiftSign_witness :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : HasZeroObject C)
      (_ : HasShift C ℤ) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive)
      (_ : Pretriangulated C) (_ : EssentiallySmall.{0} C)
      (e : C ≌ C) (_ : e.functor.CommShift ℤ) (_ : e.functor.IsTriangulated) (X : C),
      LaurentTriangulatedK0.of.{0} e X ≠ 0 ∧
      LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of.{0} e X) ≠ 0 ∧
      LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of.{0} e (e.functor.obj X)) ≠
        LaurentSpecialization.mk (-1 : ℤˣ) (LaurentTriangulatedK0.of.{0} e X) ∧
      (2 : ℤ) • LaurentSpecialization.mk (1 : ℤˣ) (LaurentTriangulatedK0.of.{0} e X) = 0 := by
  let C := HomotopyCategory.Bounded (FGModuleCat.{0} ℚ)
  let e : C ≌ C := shiftEquiv C (1 : ℤ)
  let _ : e.functor.CommShift ℤ := TauCeti.shiftFunctorCommShift C 1
  have _ : e.functor.IsTriangulated :=
    ⟨fun T hT => isomorphic_distinguished _ (Triangle.shift_distinguished T hT 1) _
      (TauCeti.shiftFunctorMapTriangleIso C 1 T)⟩
  let V : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let X : C := (HomotopyCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj V
  have hX_tri_ne : (TriangulatedK0.of.{0} X : TriangulatedK0.{0} C) ≠ 0 := by
    intro hzero
    have hsplit : SplitK0.of.{0} V = (0 : SplitK0.{0} (FGModuleCat.{0} ℚ)) := by
      apply (SplitK0.boundedHomotopyEquiv.{0} (FGModuleCat.{0} ℚ)).injective
      rw [SplitK0.boundedHomotopyEquiv_of, map_zero]
      exact hzero
    have hfin := congrArg (SplitK0.finrank.{0} ℚ) hsplit
    rw [SplitK0.finrank_of, map_zero] at hfin
    have h1 : Module.finrank ℚ V = 1 := Module.finrank_self ℚ
    rw [h1] at hfin
    exact one_ne_zero hfin
  have hIso : e.functor ≅ shiftFunctor C (1 : ℤ) := Iso.refl _
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, e, inferInstance, inferInstance, X, ?_, ?_, ?_, ?_⟩
  · intro hzero
    apply hX_tri_ne
    apply (LaurentTriangulatedK0.ofTriangulatedK0 e).injective
    rw [LaurentTriangulatedK0.ofTriangulatedK0_of, map_zero]
    exact hzero
  · intro hzero
    have heq := congrArg (laurentTriangulatedK0NegOneEquiv e hIso) hzero
    rw [laurentTriangulatedK0NegOneEquiv_mk_of, map_zero] at heq
    exact hX_tri_ne heq
  · intro heq
    rw [laurentTriangulatedK0_specialization_neg_one_shift] at heq
    have htwo : (2 : ℤ) • TriangulatedK0.of.{0} X = 0 := by
      have hmap := congrArg (laurentTriangulatedK0NegOneEquiv e hIso) heq
      rw [map_neg, laurentTriangulatedK0NegOneEquiv_mk_of] at hmap
      calc
        (2 : ℤ) • TriangulatedK0.of.{0} X
            = TriangulatedK0.of.{0} X + TriangulatedK0.of.{0} X := two_zsmul _
        _ = (-TriangulatedK0.of.{0} X) + TriangulatedK0.of.{0} X := by nth_rw 1 [← hmap]
        _ = 0 := neg_add_cancel _
    have hsplit : (2 : ℤ) • SplitK0.of.{0} V = (0 : SplitK0.{0} (FGModuleCat.{0} ℚ)) := by
      apply (SplitK0.boundedHomotopyEquiv.{0} (FGModuleCat.{0} ℚ)).injective
      rw [map_zsmul, SplitK0.boundedHomotopyEquiv_of, map_zero]
      exact htwo
    have hfin := congrArg (SplitK0.finrank.{0} ℚ) hsplit
    rw [map_zsmul, SplitK0.finrank_of, map_zero] at hfin
    have h1 : Module.finrank ℚ V = 1 := Module.finrank_self ℚ
    rw [h1] at hfin
    norm_num at hfin
  · exact laurentTriangulatedK0_two_smul_mk_one_of_iso_shiftFunctor e hIso _

end Witnesses

end CategoryTheory.LaurentK0BeckChevInterop
