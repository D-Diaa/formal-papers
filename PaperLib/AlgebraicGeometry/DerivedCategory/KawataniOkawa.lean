module

public import PaperLib.AlgebraicGeometry.DerivedCategory.CoherentSubcategory
public import PaperLib.AlgebraicGeometry.DerivedCategory.ExceptionalCollection
public import PaperLib.AlgebraicGeometry.DerivedCategory.Semiorthogonal
public import PaperLib.CategoryTheory.Triangulated.SerreFunctor
public import PaperLib.RingTheory.DerivedMorita.AdditiveEnvelope

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic

/-!
# Nontrivial Semiorthogonal Decompositions, Point Indecomposability, and Exceptional-Object Spans

Reusable triangulated and derived-categorical foundations for semiorthogonal indecomposability and
single-object exceptional admissibility:

1. **Nontrivial semiorthogonal decompositions (`ObjectProperty.HasNonzeroObject`,
   `ObjectProperty.IsProperNonzero`, `ObjectProperty.IsNontrivialSemiorthogonalDecomposition`,
   `CategoryTheory.Triangulated.HasNontrivialSemiorthogonalDecomposition`)**: characterizations via
   Serre functor orthogonal admissibility
   (`isLeftAdmissible_leftOrthogonal_of_isRightAdmissible_of_serreFunctor`,
   `isRightAdmissible_rightOrthogonal_of_isLeftAdmissible_of_serreFunctor`), and invariance under
   triangulated equivalences (`Equivalence.hasNontrivialSemiorthogonalDecomposition_iff`).
2. **Semiorthogonal indecomposability of a point**: over any field `K`, the bounded derived category
   `D^b(FGModuleCat K)` admits no nontrivial semiorthogonal decomposition
   (`not_hasNontrivialSemiorthogonalDecomposition_boundedDerived_fgModuleCat`).
3. **Thick triangulated closure, admissibility, and properness of `exceptionalSpan E`
   (Huybrechts)**: for any `K`-exceptional object `E` in a `K`-linear pretriangulated category,
   `exceptionalSpan E` is an isomorphism-closed thick triangulated subcategory; under finite
   shifted Hom support and dimension, `exceptionalSpan E` is right-, left-, and two-sided admissible
   (`IsExceptional.isRightAdmissible_exceptionalSpan`,
   `IsExceptional.isLeftAdmissible_exceptionalSpan`,
   `IsExceptional.isTwoSidedAdmissible_exceptionalSpan`,
   `IsExceptional.isTwoSidedAdmissible_exceptionalSpan_of_serreFunctor`), and is proper and nonzero
   whenever a nonzero right-orthogonal object or a mutually orthogonal pair exists.

## Main declarations

* `CategoryTheory.ObjectProperty.HasNonzeroObject`, `CategoryTheory.ObjectProperty.IsProperNonzero`,
  `CategoryTheory.ObjectProperty.IsNontrivialSemiorthogonalDecomposition`,
  `CategoryTheory.Triangulated.HasNontrivialSemiorthogonalDecomposition`.
* In `CategoryTheory.Triangulated`:
  `hasNontrivialSemiorthogonalDecomposition_iff_exists_isRightAdmissible`,
  `hasNontrivialSemiorthogonalDecomposition_iff_exists_isLeftAdmissible`,
  `hasNontrivialSemiorthogonalDecomposition_of_isTwoSidedAdmissible`,
  `isLeftAdmissible_leftOrthogonal_of_isRightAdmissible_of_serreFunctor`,
  `isRightAdmissible_rightOrthogonal_of_isLeftAdmissible_of_serreFunctor`,
  `Equivalence.hasNontrivialSemiorthogonalDecomposition_iff`,
  `not_hasNontrivialSemiorthogonalDecomposition_boundedDerived_fgModuleCat`.
* `CategoryTheory.Triangulated.exceptionalSpan`,
  `CategoryTheory.Triangulated.IsExceptional.isTriangulated_exceptionalSpan`,
  `CategoryTheory.Triangulated.IsExceptional.isThick_exceptionalSpan`,
  `CategoryTheory.Triangulated.IsExceptional.isRightAdmissible_exceptionalSpan`,
  `CategoryTheory.Triangulated.IsExceptional.isLeftAdmissible_exceptionalSpan`,
  `CategoryTheory.Triangulated.IsExceptional.isTwoSidedAdmissible_exceptionalSpan`,
  `CategoryTheory.Triangulated.IsExceptional.isTwoSidedAdmissible_exceptionalSpan_of_serreFunctor`,
  `CategoryTheory.Triangulated.IsExceptional.isProperNonzero_exceptionalSpan_of_rightOrthogonal`,
  `CategoryTheory.Triangulated.IsExceptional.isProperNonzero_exceptionalSpan_of_orthogonal_pair`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe w v u v₁ u₁ v₂ u₂

namespace CategoryTheory.ObjectProperty

section NontrivialSODDefs

variable {C : Type u} [Category.{v} C]

/-- `P : ObjectProperty C` contains at least one nonzero object. -/
def HasNonzeroObject (P : ObjectProperty C) : Prop :=
  ∃ X : C, P X ∧ ¬ Limits.IsZero X

/-- Definitional unfolding of `ObjectProperty.HasNonzeroObject`. -/
theorem hasNonzeroObject_def (P : ObjectProperty C) :
    P.HasNonzeroObject = (∃ X : C, P X ∧ ¬ Limits.IsZero X) := rfl

/-- Characterization of `ObjectProperty.HasNonzeroObject`. -/
@[simp, grind =]
theorem hasNonzeroObject_iff (P : ObjectProperty C) :
    P.HasNonzeroObject ↔ ∃ X : C, P X ∧ ¬ Limits.IsZero X := Iff.rfl

/-- `P : ObjectProperty C` is **proper and nonzero** if it contains a nonzero object and omits at
least one object of `C`. -/
def IsProperNonzero (P : ObjectProperty C) : Prop :=
  P.HasNonzeroObject ∧ ∃ Y : C, ¬ P Y

/-- Definitional unfolding of `ObjectProperty.IsProperNonzero`. -/
theorem isProperNonzero_def (P : ObjectProperty C) :
    P.IsProperNonzero = (P.HasNonzeroObject ∧ ∃ Y : C, ¬ P Y) := rfl

/-- Characterization of `ObjectProperty.IsProperNonzero`. -/
@[simp, grind =]
theorem isProperNonzero_iff (P : ObjectProperty C) :
    P.IsProperNonzero ↔ P.HasNonzeroObject ∧ ∃ Y : C, ¬ P Y := Iff.rfl

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- `(A, B)` is a **nontrivial semiorthogonal decomposition** of `C` if it is a semiorthogonal
decomposition whose components both contain nonzero objects. -/
def IsNontrivialSemiorthogonalDecomposition (A B : ObjectProperty C) : Prop :=
  A.IsSemiorthogonalDecomposition B ∧ A.HasNonzeroObject ∧ B.HasNonzeroObject

/-- Definitional unfolding of `ObjectProperty.IsNontrivialSemiorthogonalDecomposition`. -/
theorem isNontrivialSemiorthogonalDecomposition_def (A B : ObjectProperty C) :
    A.IsNontrivialSemiorthogonalDecomposition B =
      (A.IsSemiorthogonalDecomposition B ∧ A.HasNonzeroObject ∧ B.HasNonzeroObject) := rfl

/-- Characterization of `ObjectProperty.IsNontrivialSemiorthogonalDecomposition`. -/
@[simp, grind =]
theorem isNontrivialSemiorthogonalDecomposition_iff (A B : ObjectProperty C) :
    A.IsNontrivialSemiorthogonalDecomposition B ↔
      A.IsSemiorthogonalDecomposition B ∧ A.HasNonzeroObject ∧ B.HasNonzeroObject := Iff.rfl

/-- Left component of a nontrivial semiorthogonal decomposition is proper and nonzero. -/
theorem IsNontrivialSemiorthogonalDecomposition.isProperNonzero_left {A B : ObjectProperty C}
    (h : A.IsNontrivialSemiorthogonalDecomposition B) : A.IsProperNonzero := by
  have _ : A.IsSemiorthogonalDecomposition B := h.1
  obtain ⟨Y, hBY, hY0⟩ := h.2.2
  exact ⟨h.2.1, Y, fun hAY ↦ hY0 (isZero_of_mem_inf_of_isSemiorthogonalPair hAY hBY)⟩

/-- Right component of a nontrivial semiorthogonal decomposition is proper and nonzero. -/
theorem IsNontrivialSemiorthogonalDecomposition.isProperNonzero_right {A B : ObjectProperty C}
    (h : A.IsNontrivialSemiorthogonalDecomposition B) : B.IsProperNonzero := by
  have _ : A.IsSemiorthogonalDecomposition B := h.1
  obtain ⟨X, hAX, hX0⟩ := h.2.1
  exact ⟨h.2.2, X, fun hBX ↦ hX0 (isZero_of_mem_inf_of_isSemiorthogonalPair hAX hBX)⟩

/-- A right-admissible isomorphism-closed triangulated subcategory that is proper and nonzero yields
a nontrivial semiorthogonal decomposition `(P.rightOrthogonal, P)`. -/
theorem IsProperNonzero.isNontrivialSemiorthogonalDecomposition_rightOrthogonal
    {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] [P.IsRightAdmissible]
    (hP : P.IsProperNonzero) :
    P.rightOrthogonal.IsNontrivialSemiorthogonalDecomposition P := by
  obtain ⟨hP_nz, Y, hY⟩ := hP
  refine ⟨inferInstance, ⟨sodLeftObj P.rightOrthogonal P Y, sodLeftObj_prop P.rightOrthogonal P Y,
    fun hZ ↦ hY ?_⟩, hP_nz⟩
  have _ : IsIso (sodCounitMor P.rightOrthogonal P Y) :=
    (Triangle.isZero₃_iff_isIso₁ _ (sodTriangle_distinguished P.rightOrthogonal P Y)).mp hZ
  exact P.prop_of_iso (asIso (sodCounitMor P.rightOrthogonal P Y))
    (sodRightObj_prop P.rightOrthogonal P Y)

/-- A left-admissible isomorphism-closed triangulated subcategory that is proper and nonzero yields
a nontrivial semiorthogonal decomposition `(P, P.leftOrthogonal)`. -/
theorem IsProperNonzero.isNontrivialSemiorthogonalDecomposition_leftOrthogonal
    {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] [P.IsLeftAdmissible]
    (hP : P.IsProperNonzero) :
    P.IsNontrivialSemiorthogonalDecomposition P.leftOrthogonal := by
  obtain ⟨hP_nz, Y, hY⟩ := hP
  refine ⟨inferInstance, hP_nz, ⟨sodRightObj P P.leftOrthogonal Y,
    sodRightObj_prop P P.leftOrthogonal Y, fun hZ ↦ hY ?_⟩⟩
  have _ : IsIso (sodUnitMor P P.leftOrthogonal Y) :=
    (Triangle.isZero₁_iff_isIso₂ _ (sodTriangle_distinguished P P.leftOrthogonal Y)).mp hZ
  exact P.prop_of_iso (asIso (sodUnitMor P P.leftOrthogonal Y)).symm
    (sodLeftObj_prop P P.leftOrthogonal Y)

end NontrivialSODDefs

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Triangulated

section HasNontrivialSOD

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A pretriangulated category `C` **admits a nontrivial semiorthogonal decomposition** if there
exist isomorphism-closed triangulated subcategories `A, B : ObjectProperty C` forming a nontrivial
semiorthogonal decomposition `C = ⟨A, B⟩`. -/
def HasNontrivialSemiorthogonalDecomposition : Prop :=
  ∃ A B : ObjectProperty C,
    A.IsClosedUnderIsomorphisms ∧ B.IsClosedUnderIsomorphisms ∧
      A.IsTriangulated ∧ B.IsTriangulated ∧
      A.IsNontrivialSemiorthogonalDecomposition B

/-- Definitional unfolding of `HasNontrivialSemiorthogonalDecomposition`. -/
theorem hasNontrivialSemiorthogonalDecomposition_def :
    HasNontrivialSemiorthogonalDecomposition C =
      (∃ A B : ObjectProperty C,
        A.IsClosedUnderIsomorphisms ∧ B.IsClosedUnderIsomorphisms ∧
          A.IsTriangulated ∧ B.IsTriangulated ∧
          A.IsNontrivialSemiorthogonalDecomposition B) := rfl

/-- Characterization of `HasNontrivialSemiorthogonalDecomposition`. -/
@[simp, grind =]
theorem hasNontrivialSemiorthogonalDecomposition_iff :
    HasNontrivialSemiorthogonalDecomposition C ↔
      ∃ A B : ObjectProperty C,
        A.IsClosedUnderIsomorphisms ∧ B.IsClosedUnderIsomorphisms ∧
          A.IsTriangulated ∧ B.IsTriangulated ∧
          A.IsNontrivialSemiorthogonalDecomposition B := Iff.rfl

variable {C}

/-- Right-admissibility characterization of `HasNontrivialSemiorthogonalDecomposition`. -/
theorem hasNontrivialSemiorthogonalDecomposition_iff_exists_isRightAdmissible :
    HasNontrivialSemiorthogonalDecomposition C ↔
      ∃ P : ObjectProperty C,
        P.IsClosedUnderIsomorphisms ∧ P.IsTriangulated ∧
          P.IsRightAdmissible ∧ P.IsProperNonzero :=
  ⟨fun ⟨A, B, _, hB_iso, hA_tri, hB_tri, hAB⟩ ↦ by
    have _ := hA_tri; have _ := hB_tri; have _ := hAB.1
    exact ⟨B, hB_iso, hB_tri, ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition A B,
      hAB.isProperNonzero_right⟩,
   fun ⟨P, hP_iso, hP_tri, hP_adm, hP_prop⟩ ↦ by
    have _ := hP_iso; have _ := hP_tri; have _ := hP_adm
    exact ⟨P.rightOrthogonal, P, inferInstance, hP_iso, inferInstance, hP_tri,
      hP_prop.isNontrivialSemiorthogonalDecomposition_rightOrthogonal⟩⟩

/-- Left-admissibility characterization of `HasNontrivialSemiorthogonalDecomposition`. -/
theorem hasNontrivialSemiorthogonalDecomposition_iff_exists_isLeftAdmissible :
    HasNontrivialSemiorthogonalDecomposition C ↔
      ∃ P : ObjectProperty C,
        P.IsClosedUnderIsomorphisms ∧ P.IsTriangulated ∧
          P.IsLeftAdmissible ∧ P.IsProperNonzero :=
  ⟨fun ⟨A, B, hA_iso, _, hA_tri, hB_tri, hAB⟩ ↦ by
    have _ := hA_tri; have _ := hB_tri; have _ := hAB.1
    exact ⟨A, hA_iso, hA_tri, ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition A B,
      hAB.isProperNonzero_left⟩,
   fun ⟨P, hP_iso, hP_tri, hP_adm, hP_prop⟩ ↦ by
    have _ := hP_iso; have _ := hP_tri; have _ := hP_adm
    exact ⟨P, P.leftOrthogonal, hP_iso, inferInstance, hP_tri, inferInstance,
      hP_prop.isNontrivialSemiorthogonalDecomposition_leftOrthogonal⟩⟩

/-- Any proper nonzero two-sided admissible isomorphism-closed triangulated subcategory yields a
nontrivial semiorthogonal decomposition. -/
theorem hasNontrivialSemiorthogonalDecomposition_of_isTwoSidedAdmissible
    {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    [P.IsTwoSidedAdmissible] (hP : P.IsProperNonzero) :
    HasNontrivialSemiorthogonalDecomposition C :=
  hasNontrivialSemiorthogonalDecomposition_iff_exists_isRightAdmissible.mpr
    ⟨P, inferInstance, inferInstance, inferInstance, hP⟩

/-- In the presence of a triangulated Serre functor `S : SerreFunctor K C`, for any
right-admissible triangulated subcategory `P`, its left orthogonal `P.leftOrthogonal` forms a
semiorthogonal decomposition `⟨P.leftOrthogonal, P.map S.inverse⟩` and is therefore left-admissible.
When `P` is two-sided admissible, both `P.rightOrthogonal` and
`P.leftOrthogonal` are two-sided admissible (`SerreFunctor.isTwoSidedAdmissible_rightOrthogonal`,
`SerreFunctor.isTwoSidedAdmissible_leftOrthogonal`). -/
theorem isLeftAdmissible_leftOrthogonal_of_isRightAdmissible_of_serreFunctor
    {K : Type w} [Field K] [Linear K C] (S : SerreFunctor K C) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (P : ObjectProperty C) [P.IsTriangulated] [P.IsRightAdmissible] :
    P.leftOrthogonal.IsLeftAdmissible := by
  let _ : S.inverse.CommShift ℤ := S.toEquivalence.commShiftInverse ℤ
  let _ : S.toEquivalence.CommShift ℤ := S.toEquivalence.commShift_of_functor ℤ
  have _ : S.toEquivalence.IsTriangulated := Equivalence.IsTriangulated.mk' S.toEquivalence ‹_›
  let Q : ObjectProperty C := P.map S.inverse
  have hPair : ObjectProperty.IsSemiorthogonalPair P.leftOrthogonal Q :=
    { hom_eq_zero := by
        rintro _ Y ⟨U, hU, ⟨eU⟩⟩ hY f
        have hSY : P.rightOrthogonal (S.functor.obj Y) :=
          (S.leftOrthogonal_iff_rightOrthogonal_obj P Y).mp hY
        have hf0 : eU.hom ≫ f = 0 := by
          have h1 : (S.counitIso.app U).inv ≫ S.functor.map (eU.hom ≫ f) = 0 := hSY _ hU
          exact S.functor.map_injective
            (((cancel_epi (S.counitIso.app U).inv).mp (h1.trans comp_zero.symm)).trans
              (S.functor.map_zero _ _).symm)
        exact (cancel_epi eU.hom).mp (hf0.trans comp_zero.symm) }
  have hSOD : P.leftOrthogonal.IsSemiorthogonalDecomposition Q :=
    { toIsSemiorthogonalPair := hPair
      exists_distTriang := fun Z ↦ by
        let T := ObjectProperty.sodTriangle P.rightOrthogonal P (S.functor.obj Z)
        have hT := ObjectProperty.sodTriangle_distinguished P.rightOrthogonal P (S.functor.obj Z)
        have hU : Q (S.inverse.obj T.obj₁) :=
          ⟨T.obj₁, ObjectProperty.sodRightObj_prop P.rightOrthogonal P _, ⟨Iso.refl _⟩⟩
        have hV : P.leftOrthogonal (S.inverse.obj T.obj₃) :=
          (S.rightOrthogonal_iff_leftOrthogonal_inverse_obj P T.obj₃).mp
            (ObjectProperty.sodLeftObj_prop P.rightOrthogonal P _)
        let eZ : Z ≅ S.inverse.obj T.obj₂ := S.unitIso.app Z
        let T' : Triangle C := Triangle.mk (S.inverse.map T.mor₁ ≫ eZ.inv)
          (eZ.hom ≫ S.inverse.map T.mor₂)
          (S.inverse.map T.mor₃ ≫ (S.inverse.commShiftIso (1 : ℤ)).hom.app T.obj₁)
        have hIso : T' ≅ S.inverse.mapTriangle.obj T :=
          Triangle.isoMk _ _ (Iso.refl _) eZ (Iso.refl _)
            (by simp [T']) (by simp [T']) (by simp [T'])
        exact ⟨S.inverse.obj T.obj₁, S.inverse.obj T.obj₃, T'.mor₁, T'.mor₂, T'.mor₃, hU, hV,
          isomorphic_distinguished _ (S.inverse.map_distinguished T hT) _ hIso⟩ }
  exact ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition P.leftOrthogonal Q

/-- Dually, in the presence of a triangulated Serre functor `S : SerreFunctor K C`, for any
left-admissible triangulated subcategory `P`, its right orthogonal `P.rightOrthogonal` forms a
semiorthogonal decomposition `⟨P.map S.functor, P.rightOrthogonal⟩` and is therefore
right-admissible (hence two-sided admissible whenever `P` is right-admissible, recovering
`SerreFunctor.isTwoSidedAdmissible_rightOrthogonal`). -/
theorem isRightAdmissible_rightOrthogonal_of_isLeftAdmissible_of_serreFunctor
    {K : Type w} [Field K] [Linear K C] (S : SerreFunctor K C) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (P : ObjectProperty C) [P.IsTriangulated] [P.IsLeftAdmissible] :
    P.rightOrthogonal.IsRightAdmissible := by
  let Q : ObjectProperty C := P.map S.functor
  have hPair : ObjectProperty.IsSemiorthogonalPair Q P.rightOrthogonal :=
    { hom_eq_zero := by
        rintro Y _ hY ⟨X, hX, ⟨eX⟩⟩ g
        have h0 : g ≫ eX.inv = 0 :=
          (S.hom_eq_zero_iff X Y).mp (fun f ↦ hY f hX) (g ≫ eX.inv)
        exact (cancel_mono eX.inv).mp (h0.trans zero_comp.symm) }
  have hSOD : Q.IsSemiorthogonalDecomposition P.rightOrthogonal :=
    { toIsSemiorthogonalPair := hPair
      exists_distTriang := fun Z ↦ by
        let T := ObjectProperty.sodTriangle P P.leftOrthogonal (S.inverse.obj Z)
        have hT := ObjectProperty.sodTriangle_distinguished P P.leftOrthogonal (S.inverse.obj Z)
        have hSW : P.rightOrthogonal (S.functor.obj T.obj₁) :=
          (S.leftOrthogonal_iff_rightOrthogonal_obj P T.obj₁).mp
            (ObjectProperty.sodRightObj_prop P P.leftOrthogonal _)
        have hSX : Q (S.functor.obj T.obj₃) :=
          ⟨T.obj₃, ObjectProperty.sodLeftObj_prop P P.leftOrthogonal _, ⟨Iso.refl _⟩⟩
        let eZ : S.functor.obj T.obj₂ ≅ Z := S.counitIso.app Z
        let T' : Triangle C := Triangle.mk (S.functor.map T.mor₁ ≫ eZ.hom)
          (eZ.inv ≫ S.functor.map T.mor₂)
          (S.functor.map T.mor₃ ≫ (S.functor.commShiftIso (1 : ℤ)).hom.app T.obj₁)
        have hIso : T' ≅ S.functor.mapTriangle.obj T :=
          Triangle.isoMk _ _ (Iso.refl _) eZ.symm (Iso.refl _)
            (by simp [T']) (by simp [T']) (by simp [T'])
        exact ⟨S.functor.obj T.obj₁, S.functor.obj T.obj₃, T'.mor₁, T'.mor₂, T'.mor₃, hSW, hSX,
          isomorphic_distinguished _ (S.functor.map_distinguished T hT) _ hIso⟩ }
  exact ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition Q P.rightOrthogonal

/-- Transfer of `HasNontrivialSemiorthogonalDecomposition` along a triangulated equivalence. -/
theorem HasNontrivialSemiorthogonalDecomposition.of_equivalence
    {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    (hC : HasNontrivialSemiorthogonalDecomposition C) :
    HasNontrivialSemiorthogonalDecomposition D := by
  let _ : e.inverse.CommShift ℤ := e.commShiftInverse ℤ
  have _ : e.CommShift ℤ := e.commShift_of_functor ℤ
  have _ : e.IsTriangulated := Equivalence.IsTriangulated.mk' e inferInstance
  have _ : e.inverse.Additive := e.inverse_additive
  rcases hC with ⟨A, B, hA_iso, hB_iso, hA_tri, hB_tri, hAB_sod, ⟨X₀, hAX₀, hX₀⟩, ⟨Y₀, hBY₀, hY₀⟩⟩
  let A' : ObjectProperty D := A.inverseImage e.inverse
  let B' : ObjectProperty D := B.inverseImage e.inverse
  have _ := hA_iso; have _ := hB_iso; have _ := hA_tri; have _ := hB_tri; have _ := hAB_sod
  have hPair : A'.IsSemiorthogonalPair B' := ⟨fun U V hBU hAV f ↦
    e.inverse.map_injective ((ObjectProperty.IsSemiorthogonalPair.eq_zero (A := A) (B := B) hBU
      hAV _).trans (e.inverse.map_zero _ _).symm)⟩
  have hSOD : A'.IsSemiorthogonalDecomposition B' :=
    (ObjectProperty.isSemiorthogonalDecomposition_iff A' B').mpr ⟨hPair, fun Z ↦ by
      let T := ObjectProperty.sodTriangle A B (e.inverse.obj Z)
      have hT : T ∈ distTriang C := ObjectProperty.sodTriangle_distinguished A B (e.inverse.obj Z)
      let eZ : e.functor.obj T.obj₂ ≅ Z := e.counitIso.app Z
      let T' : Triangle D := Triangle.mk (e.functor.map T.mor₁ ≫ eZ.hom)
        (eZ.inv ≫ e.functor.map T.mor₂)
        (e.functor.map T.mor₃ ≫ (e.functor.commShiftIso (1 : ℤ)).hom.app T.obj₁)
      have hIso : T' ≅ e.functor.mapTriangle.obj T :=
        Triangle.isoMk _ _ (Iso.refl _) eZ.symm (Iso.refl _)
          (by simp [T']) (by simp [T']) (by simp [T'])
      exact ⟨e.functor.obj T.obj₁, e.functor.obj T.obj₃, T'.mor₁, T'.mor₂, T'.mor₃,
        B.prop_of_iso (e.unitIso.app T.obj₁) (ObjectProperty.sodRightObj_prop A B _),
        A.prop_of_iso (e.unitIso.app T.obj₃) (ObjectProperty.sodLeftObj_prop A B _),
        isomorphic_distinguished _ (e.functor.map_distinguished T hT) _ hIso⟩⟩
  exact ⟨A', B', inferInstance, inferInstance, inferInstance, inferInstance, hSOD,
    ⟨e.functor.obj X₀, A.prop_of_iso (e.unitIso.app X₀) hAX₀,
      fun hZ ↦ hX₀ ((e.inverse.map_isZero hZ).of_iso (e.unitIso.app X₀))⟩,
    ⟨e.functor.obj Y₀, B.prop_of_iso (e.unitIso.app Y₀) hBY₀,
      fun hZ ↦ hY₀ ((e.inverse.map_isZero hZ).of_iso (e.unitIso.app Y₀))⟩⟩

/-- Equivalence invariance of `HasNontrivialSemiorthogonalDecomposition`. -/
theorem Equivalence.hasNontrivialSemiorthogonalDecomposition_iff
    {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    HasNontrivialSemiorthogonalDecomposition C ↔ HasNontrivialSemiorthogonalDecomposition D := by
  let _ : e.inverse.CommShift ℤ := e.commShiftInverse ℤ
  have _ : e.CommShift ℤ := e.commShift_of_functor ℤ
  have _ : e.IsTriangulated := Equivalence.IsTriangulated.mk' e inferInstance
  exact ⟨fun h ↦ h.of_equivalence e, fun h ↦ h.of_equivalence e.symm⟩

end HasNontrivialSOD

section PointDerivedIndecomposability

/-- Over any field `K`, the bounded derived category `D^b(FGModuleCat K)` of finite-dimensional
`K`-vector spaces admits **no** nontrivial semiorthogonal decomposition. -/
theorem not_hasNontrivialSemiorthogonalDecomposition_boundedDerived_fgModuleCat
    (K : Type u) [Field K] [HasDerivedCategory.{w} (FGModuleCat.{u} K)] :
    ¬ HasNontrivialSemiorthogonalDecomposition (DerivedCategory.Bounded (FGModuleCat.{u} K)) := by
  rintro ⟨A, B, hA_iso, hB_iso, hA_tri, hB_tri, hAB_sod, ⟨X, hAX, hX0⟩, ⟨Y, hBY, hY0⟩⟩
  have _ := hA_iso; have _ := hB_iso; have _ := hA_tri; have _ := hB_tri; have _ := hAB_sod
  have _ : A.IsStableUnderRetracts :=
    ObjectProperty.isStableUnderRetracts_left_of_isSemiorthogonalDecomposition A B
  have _ : B.IsStableUnderRetracts :=
    ObjectProperty.isStableUnderRetracts_right_of_isSemiorthogonalDecomposition A B
  let S₀ : DerivedCategory.Bounded (FGModuleCat.{u} K) :=
    (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} K) 0).obj (FGModuleCat.of K K)
  have hmem : ∀ (P : ObjectProperty (DerivedCategory.Bounded (FGModuleCat.{u} K)))
      [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] [P.IsStableUnderRetracts]
      (Z : DerivedCategory.Bounded (FGModuleCat.{u} K)), P Z → ¬ IsZero Z → P S₀ := by
    intro P _ _ _ Z hPZ hZ0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Z.property
    obtain ⟨K_rep, _, _, ⟨eZ⟩⟩ := Z.obj.exists_iso_Q_obj_of_isGE_of_isLE a b
    have _ : ∀ i : ℤ, Projective (K_rep.homology i) := fun _ ↦ FGModuleCat.projective K _
    let sec (i : ℤ) : K_rep.homology i ⟶ K_rep.cycles i :=
      Projective.factorThru (𝟙 _) (K_rep.homologyπ i)
    have _ : QuasiIso (K_rep.fromGraded sec) :=
      HomologicalComplex.quasiIso_fromGraded K_rep sec fun i ↦ by
        dsimp [sec]; rw [Projective.factorThru_comp]; infer_instance
    let G : CochainComplex (FGModuleCat.{u} K) ℤ :=
      HomologicalComplex.graded (.up ℤ) (fun i ↦ K_rep.homology i)
    have hZ_hom (i : ℤ) (hZi : IsZero (K_rep.X i)) : IsZero (K_rep.homology i) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (K_rep.homologyπ i), comp_zero, Category.comp_id]
      have hc : IsZero (K_rep.cycles i) := by
        rw [IsZero.iff_id_eq_zero, ← cancel_mono (K_rep.iCycles i), Category.id_comp, zero_comp]
        exact hZi.eq_of_tgt _ 0
      exact hc.eq_of_src _ 0
    have _ : G.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ _).mpr
      fun i hi ↦ hZ_hom i (K_rep.isZero_of_isStrictlyGE a i hi)
    have _ : G.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).mpr
      fun i hi ↦ hZ_hom i (K_rep.isZero_of_isStrictlyLE b i hi)
    have hGb : DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj G) :=
      (DerivedCategory.cohomologicalBounded_Q_obj_of_isStrictlyGE_of_isStrictlyLE
        (P := ⊤) G a b (fun _ ↦ trivial)).2
    let G_b : DerivedCategory.Bounded (FGModuleCat.{u} K) := ⟨DerivedCategory.Q.obj G, hGb⟩
    have hQiso : IsIso (DerivedCategory.Q.map (K_rep.fromGraded sec)) := inferInstance
    let eGZ : G_b ≅ Z := DerivedCategory.Bounded.ι.preimageIso (@asIso _ _ _ _ _ hQiso ≪≫ eZ.symm)
    have hPG : P G_b := P.prop_of_iso eGZ.symm hPZ
    obtain ⟨n, hn'⟩ : ∃ n : ℤ, ¬ IsZero (K_rep.homology n) := by
      by_contra hall; push Not at hall
      have hG0 : IsZero G := (IsZero.iff_id_eq_zero G).mpr <|
        HomologicalComplex.hom_ext _ _ fun i ↦ (hall i).eq_of_src _ _
      have hQG0 : IsZero G_b := (IsZero.iff_id_eq_zero G_b).mpr <|
        DerivedCategory.Bounded.ι.map_injective <|
          (DerivedCategory.Bounded.ι.map_id G_b).trans
            (((DerivedCategory.Q.map_isZero hG0).eq_of_src _ 0).trans
              (DerivedCategory.Bounded.ι.map_zero G_b G_b).symm)
      exact hZ0 (hQG0.of_iso eGZ.symm)
    let Hn : FGModuleCat.{u} K := K_rep.homology n
    let Sn : CochainComplex (FGModuleCat.{u} K) ℤ :=
      (HomologicalComplex.single (FGModuleCat.{u} K) (.up ℤ) n).obj Hn
    let ιSn : Sn ⟶ G :=
      { f := fun i ↦ if h : i = n then eqToHom (by subst h; simp [Sn, G, Hn]) else 0
        comm' := fun i j _ ↦ by
          rw [show G.d i j = 0 from rfl, HomologicalComplex.single_obj_d, comp_zero, zero_comp] }
    let πSn : G ⟶ Sn :=
      { f := fun i ↦ if h : i = n then eqToHom (by subst h; simp [Sn, G, Hn]) else 0
        comm' := fun i j _ ↦ by
          rw [show G.d i j = 0 from rfl, HomologicalComplex.single_obj_d, comp_zero, zero_comp] }
    have hretract_Sn : ιSn ≫ πSn = 𝟙 Sn :=
      HomologicalComplex.hom_ext _ _ fun i ↦ by
        by_cases h : i = n
        · subst h; simp [ιSn, πSn]
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ h).eq_of_src _ _
    let Sn_b : DerivedCategory.Bounded (FGModuleCat.{u} K) :=
      (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} K) n).obj Hn
    let eSn : Sn_b.obj ≅ DerivedCategory.Q.obj Sn :=
      (DerivedCategory.singleFunctorIsoCompQ (FGModuleCat.{u} K) n).app Hn
    have hPSn : P Sn_b := P.prop_of_retract
      { i := ObjectProperty.homMk (eSn.hom ≫ DerivedCategory.Q.map ιSn)
        r := ObjectProperty.homMk (DerivedCategory.Q.map πSn ≫ eSn.inv)
        retract := ObjectProperty.hom_ext _ <| by
          dsimp; rw [Category.assoc, ← Category.assoc (DerivedCategory.Q.map ιSn),
            ← DerivedCategory.Q.map_comp, hretract_Sn, DerivedCategory.Q.map_id,
            Category.id_comp, eSn.hom_inv_id] } hPG
    let Sn0 : DerivedCategory.Bounded (FGModuleCat.{u} K) :=
      (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} K) 0).obj Hn
    let eShift : Sn_b⟦n⟧ ≅ Sn0 := DerivedCategory.Bounded.ι.preimageIso <|
      (DerivedCategory.Bounded.ι.commShiftIso n).app Sn_b ≪≫
        ((DerivedCategory.singleFunctors (FGModuleCat.{u} K)).shiftIso n 0 n (by lia)).app Hn
    have hPSn0 : P Sn0 := P.prop_of_iso eShift (P.le_shift n Sn_b hPSn)
    obtain ⟨v, hv⟩ : ∃ v : Hn, v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hn' ((IsZero.iff_id_eq_zero Hn).mpr (FGModuleCat.hom_ext <| LinearMap.ext hall))
    let b := Module.Free.chooseBasis K Hn
    obtain ⟨j₀, _⟩ : ∃ j, b.repr v j ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (b.repr.injective (by ext j; simp [hc j]))
    let iK : FGModuleCat.of K K ⟶ Hn := FGModuleCat.ofHom (LinearMap.toSpanSingleton K Hn (b j₀))
    let rK : Hn ⟶ FGModuleCat.of K K := FGModuleCat.ofHom (b.coord j₀)
    have hriK : iK ≫ rK = 𝟙 (FGModuleCat.of K K) := FGModuleCat.hom_ext <| LinearMap.ext fun c ↦ by
      change (b.coord j₀) (c • b j₀) = c; simp [b.coord_apply, b.repr_self]
    exact P.prop_of_retract
      { i := (TauCeti.DerivedCategory.Bounded.singleFunctor _ 0).map iK
        r := (TauCeti.DerivedCategory.Bounded.singleFunctor _ 0).map rK
        retract := by rw [← Functor.map_comp, hriK, Functor.map_id] } hPSn0
  have hZS₀ : IsZero S₀ :=
    ObjectProperty.isZero_of_mem_inf_of_isSemiorthogonalPair (hmem A X hAX hX0) (hmem B Y hBY hY0)
  have hZV : IsZero (FGModuleCat.of K K) :=
    ((DerivedCategory.homologyFunctor _ 0).map_isZero
      (DerivedCategory.Bounded.ι.map_isZero hZS₀)).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm.app (FGModuleCat.of K K))
  exact one_ne_zero <| DFunLike.congr_fun
    (congrArg (fun f : FGModuleCat.of K K ⟶ FGModuleCat.of K K ↦ f.hom.hom)
      ((IsZero.iff_id_eq_zero _).mp hZV)) (1 : K)

end PointDerivedIndecomposability

section ExceptionalSpanSection

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [Linear K C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear K] [Pretriangulated C]

/-- The **exceptional span** `⟨E⟩` of an object `E : C`: the isomorphism-closed full subcategory
of objects isomorphic to finite biproducts `⨁ i : Fin m, E⟦d i⟧` of integer shifts of `E`. -/
def exceptionalSpan (E : C) : ObjectProperty C :=
  fun X ↦ ∃ (m : ℕ) (d : Fin m → ℤ), Nonempty (X ≅ ⨁ fun i : Fin m ↦ E⟦d i⟧)

/-- Definitional unfolding of `CategoryTheory.Triangulated.exceptionalSpan`. -/
theorem exceptionalSpan_def (E : C) :
    exceptionalSpan E =
      fun X ↦ ∃ (m : ℕ) (d : Fin m → ℤ), Nonempty (X ≅ ⨁ fun i : Fin m ↦ E⟦d i⟧) := rfl

/-- Characterization of membership in `exceptionalSpan E`. -/
@[simp, grind =]
theorem mem_exceptionalSpan_iff (E X : C) :
    exceptionalSpan E X ↔
      ∃ (m : ℕ) (d : Fin m → ℤ), Nonempty (X ≅ ⨁ fun i : Fin m ↦ E⟦d i⟧) := Iff.rfl

/-- `exceptionalSpan E` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExceptionalSpan (E : C) :
    (exceptionalSpan E).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨m, d, ⟨e'⟩⟩ ↦ ⟨m, d, ⟨e.symm ≪≫ e'⟩⟩

private theorem isZero_biproduct_fin_zero (f : Fin 0 → C) : IsZero (⨁ f) :=
  (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ i.elim0)

/-- `exceptionalSpan E` contains every zero object. -/
instance instContainsZeroExceptionalSpan (E : C) : (exceptionalSpan E).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, 0, Fin.elim0,
    ⟨(isZero_zero C).iso (isZero_biproduct_fin_zero _)⟩⟩

/-- Every shift `E⟦n⟧` belongs to `exceptionalSpan E`. -/
theorem mem_exceptionalSpan_shift_self (E : C) (n : ℤ) : exceptionalSpan E (E⟦n⟧) :=
  ⟨1, fun _ ↦ n, ⟨{ hom := biproduct.ι (fun _ : Fin 1 ↦ E⟦n⟧) 0
                    inv := biproduct.π (fun _ : Fin 1 ↦ E⟦n⟧) 0
                    hom_inv_id := biproduct.ι_π_self _ 0
                    inv_hom_id := biproduct.hom_ext' _ _ fun j ↦ by
                      rw [Subsingleton.elim j 0]; simp }⟩⟩

/-- `E` itself belongs to `exceptionalSpan E`. -/
theorem mem_exceptionalSpan_self (E : C) : exceptionalSpan E E :=
  (exceptionalSpan E).prop_of_iso ((shiftFunctorZero C ℤ).app E)
    (mem_exceptionalSpan_shift_self E 0)

/-- `exceptionalSpan E` is stable under integer shifts. -/
instance instIsStableUnderShiftExceptionalSpan (E : C) :
    (exceptionalSpan E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun _ ⟨m, d, ⟨e⟩⟩ ↦ ⟨m, fun i ↦ d i + a,
    ⟨(shiftFunctor C a).mapIso e ≪≫ (shiftFunctor C a).mapBiproduct (fun i ↦ E⟦d i⟧) ≪≫
      biproduct.mapIso (fun i ↦ (shiftFunctorAdd' C (d i) a (d i + a) rfl).symm.app E)⟩⟩⟩

private noncomputable def biproductReindexIso {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    (eqv : J₁ ≃ J₂) (f : J₂ → C) : (⨁ fun i : J₁ ↦ f (eqv i)) ≅ ⨁ f where
  hom := biproduct.desc fun i ↦ biproduct.ι f (eqv i)
  inv := biproduct.desc fun j ↦
    eqToHom (congrArg f (eqv.apply_symm_apply j).symm) ≫
      biproduct.ι (fun i : J₁ ↦ f (eqv i)) (eqv.symm j)
  hom_inv_id := biproduct.hom_ext' _ _ fun i ↦ by
    have hcomp : ∀ (k : J₁) (hk : k = i),
        eqToHom (congrArg f (congrArg eqv hk).symm) ≫ biproduct.ι (fun r : J₁ ↦ f (eqv r)) k =
          biproduct.ι (fun r : J₁ ↦ f (eqv r)) i := by rintro _ rfl; simp
    simp only [biproduct.ι_desc_assoc, biproduct.ι_desc, Category.comp_id]
    exact hcomp (eqv.symm (eqv i)) (eqv.symm_apply_apply i)
  inv_hom_id := biproduct.hom_ext' _ _ fun j ↦ by
    have hcomp : ∀ (k : J₂) (hk : k = j),
        eqToHom (congrArg f hk.symm) ≫ biproduct.ι f k = biproduct.ι f j := by rintro _ rfl; simp
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc, Category.comp_id]
    exact hcomp (eqv (eqv.symm j)) (eqv.apply_symm_apply j)

/-- Any finite biproduct indexed by `J` (`[Fintype J]`) of shifts of `E` lies in
`exceptionalSpan E`. -/
theorem mem_exceptionalSpan_biproduct {J : Type} [Finite J] (E : C) (d : J → ℤ)
    [HasBiproduct (fun j : J ↦ E⟦d j⟧)] :
    exceptionalSpan E (⨁ fun j : J ↦ E⟦d j⟧) := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  let eqv := Fintype.equivFin J
  exact ⟨Fintype.card J, d ∘ eqv.symm, ⟨(biproductReindexIso eqv.symm (fun j : J ↦ E⟦d j⟧)).symm⟩⟩

/-- `exceptionalSpan E` is closed under binary biproducts. -/
theorem exceptionalSpan_biprod {E X Y : C} (hX : exceptionalSpan E X) (hY : exceptionalSpan E Y) :
    exceptionalSpan E (X ⊞ Y) := by
  rcases hX with ⟨m, a, ⟨eX⟩⟩; rcases hY with ⟨r, b, ⟨eY⟩⟩
  let eSum : ⨁ Sum.elim (fun i ↦ E⟦a i⟧) (fun j ↦ E⟦b j⟧) ≅
      (⨁ fun i ↦ E⟦a i⟧) ⊞ (⨁ fun j ↦ E⟦b j⟧) :=
    TauCeti.biproductSumIso (fun i ↦ E⟦a i⟧) (fun j ↦ E⟦b j⟧)
  have hmem : exceptionalSpan E (⨁ Sum.elim (fun i ↦ E⟦a i⟧) (fun j ↦ E⟦b j⟧)) := by
    have heq : Sum.elim (fun i ↦ E⟦a i⟧) (fun j ↦ E⟦b j⟧) = fun s ↦ E⟦Sum.elim a b s⟧ := by
      funext s; cases s <;> rfl
    rw [heq]; exact mem_exceptionalSpan_biproduct E (Sum.elim a b)
  exact (exceptionalSpan E).prop_of_iso (eSum ≪≫ biprod.mapIso eX.symm eY.symm) hmem

@[simps! hom inv]
private noncomputable def biproductSplitAt {m : ℕ} (f : Fin (m + 1) → C) (p : Fin (m + 1)) :
    (⨁ f) ≅ f p ⊞ (⨁ fun i : Fin m ↦ f (p.succAbove i)) where
  hom := biproduct.desc (Fin.insertNth p biprod.inl
    (fun i ↦ biproduct.ι (fun j : Fin m ↦ f (p.succAbove j)) i ≫ biprod.inr))
  inv := biprod.desc (biproduct.ι f p) (biproduct.desc fun i ↦ biproduct.ι f (p.succAbove i))
  hom_inv_id := biproduct.hom_ext' _ _ (Fin.succAboveCases p (by simp) (fun i ↦ by simp))
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp
    · apply biproduct.hom_ext'; intro i; apply biprod.hom_ext <;> simp

omit [HasZeroObject C] [Pretriangulated C] in
private theorem hom_shift_eq_zero_of_ne {E : C} (hE : IsExceptional K E) {a b : ℤ} (hab : a ≠ b)
    (φ : E⟦a⟧ ⟶ E⟦b⟧) : φ = 0 := by
  let e : (E⟦a⟧)⟦b - a⟧ ≅ E⟦b⟧ := (shiftFunctorAdd' C a (b - a) b (by lia)).symm.app E
  exact (cancel_mono e.inv).mp
    (((hE.shift a).hom_shift_eq_zero (sub_ne_zero.mpr hab.symm) (φ ≫ e.inv)).trans zero_comp.symm)

omit [HasZeroObject C] [Pretriangulated C] in
private theorem exists_smul_id_of_hom_shift {E : C} (hE : IsExceptional K E) (a : ℤ)
    (φ : E⟦a⟧ ⟶ E⟦a⟧) : ∃ c : K, φ = c • 𝟙 (E⟦a⟧) := by
  obtain ⟨c, hc⟩ := (hE.shift a).1.2 φ
  exact ⟨c, hc.symm⟩

@[simps]
private noncomputable def biprodUpperShear (X Y : C) (u : X ⟶ Y) : (X ⊞ Y) ≅ (X ⊞ Y) where
  hom := biprod.desc (biprod.inl + u ≫ biprod.inr) biprod.inr
  inv := biprod.desc (biprod.inl - u ≫ biprod.inr) biprod.inr
  hom_inv_id := by ext <;> simp [Preadditive.add_comp]
  inv_hom_id := by ext <;> simp [Preadditive.sub_comp]

@[simps]
private noncomputable def biprodLowerShear (X Y : C) (v : Y ⟶ X) : (X ⊞ Y) ≅ (X ⊞ Y) where
  hom := biprod.desc biprod.inl (v ≫ biprod.inl + biprod.inr)
  inv := biprod.desc biprod.inl (-(v ≫ biprod.inl) + biprod.inr)
  hom_inv_id := by ext <;> simp [Preadditive.add_comp]
  inv_hom_id := by ext <;> simp [Preadditive.add_comp]

private noncomputable def biprodIsoBoolPi {X Y : C} (F : Bool → C)
    (eF : F false = X) (eT : F true = Y) : X ⊞ Y ≅ ∏ᶜ F where
  hom := Pi.lift (Bool.rec (biprod.fst ≫ eqToHom eF.symm) (biprod.snd ≫ eqToHom eT.symm))
  inv := Pi.π F false ≫ eqToHom eF ≫ biprod.inl + Pi.π F true ≫ eqToHom eT ≫ biprod.inr
  hom_inv_id := by
    subst eF; subst eT
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [Preadditive.comp_add]
  inv_hom_id := Limits.Pi.hom_ext _ _ fun x ↦ by
    subst eF; subst eT
    cases x <;> simp [Preadditive.add_comp]

@[reassoc]
private theorem biprodIsoBoolPi_hom_π_false {X Y : C} (F : Bool → C)
    (eF : F false = X) (eT : F true = Y) :
    (biprodIsoBoolPi F eF eT).hom ≫ Pi.π F false = biprod.fst ≫ eqToHom eF.symm :=
  Pi.lift_comp_π _ false

@[reassoc]
private theorem biprodIsoBoolPi_hom_π_true {X Y : C} (F : Bool → C)
    (eF : F false = X) (eT : F true = Y) :
    (biprodIsoBoolPi F eF eT).hom ≫ Pi.π F true = biprod.snd ≫ eqToHom eT.symm :=
  Pi.lift_comp_π _ true

private theorem distTriang_biprod_id_left (S : C) {U V W : C} (f : U ⟶ V) (p : V ⟶ W)
    (q : W ⟶ U⟦(1 : ℤ)⟧) (hT : Triangle.mk f p q ∈ distTriang C) :
    Triangle.mk (biprod.map (𝟙 S) f) (biprod.snd ≫ p)
      (q ≫ (shiftFunctor C (1 : ℤ)).map biprod.inr) ∈ distTriang C := by
  let fam : Bool → Triangle C := fun
    | false => contractibleTriangle S
    | true => Triangle.mk f p q
  have hfam : ∀ x : Bool, fam x ∈ distTriang C := fun
    | false => contractible_distinguished S
    | true => hT
  have h1f : (fam false).obj₁ = S := rfl
  have h1t : (fam true).obj₁ = U := rfl
  have h2f : (fam false).obj₂ = S := rfl
  have h2t : (fam true).obj₂ = V := rfl
  let e3 : W ≅ ∏ᶜ fun x ↦ (fam x).obj₃ :=
    { hom := Pi.lift fun
        | false => 0
        | true => 𝟙 W
      inv := Pi.π (fun x ↦ (fam x).obj₃) true
      hom_inv_id := by simp [fam]
      inv_hom_id := Limits.Pi.hom_ext _ _ fun
        | false => (isZero_zero C).eq_of_tgt _ _
        | true => by simp [fam] }
  refine isomorphic_distinguished _ (productTriangle_distinguished fam hfam) _
    (Triangle.isoMk _ _ (biprodIsoBoolPi _ h1f h1t) (biprodIsoBoolPi _ h2f h2t) e3 ?_ ?_ ?_)
  · refine Limits.Pi.hom_ext _ _ fun x ↦ ?_
    dsimp only [productTriangle, Triangle.mk_mor₁]
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
    cases x
    · rw [biprodIsoBoolPi_hom_π_false, biprodIsoBoolPi_hom_π_false_assoc]
      change biprod.map (𝟙 S) f ≫ biprod.fst ≫ 𝟙 S = biprod.fst ≫ 𝟙 S ≫ 𝟙 S; simp
    · rw [biprodIsoBoolPi_hom_π_true, biprodIsoBoolPi_hom_π_true_assoc]
      change biprod.map (𝟙 S) f ≫ biprod.snd ≫ 𝟙 V = biprod.snd ≫ 𝟙 U ≫ f; simp
  · refine Limits.Pi.hom_ext _ _ fun x ↦ ?_
    cases x
    · exact (isZero_zero C).eq_of_tgt _ _
    · dsimp only [productTriangle, Triangle.mk_mor₂]
      simp only [Category.assoc, Limits.Pi.map_π]
      rw [biprodIsoBoolPi_hom_π_true_assoc]
      have h3t : e3.hom ≫ Pi.π (fun y ↦ (fam y).obj₃) true = (𝟙 W : W ⟶ (fam true).obj₃) :=
        Pi.lift_comp_π _ true
      rw [h3t]; change biprod.snd ≫ p ≫ 𝟙 W = biprod.snd ≫ 𝟙 V ≫ p; simp
  · simp only [productTriangle, Triangle.mk_mor₃]
    rw [← cancel_mono (piComparison (shiftFunctor C (1 : ℤ)) (fun x ↦ (fam x).obj₁))]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine Limits.Pi.hom_ext _ _ fun x ↦ ?_
    simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π]
    rw [← Functor.map_comp, ← Functor.map_comp]
    cases x
    · rw [biprodIsoBoolPi_hom_π_false]
      have h0f : (biprod.inr : U ⟶ S ⊞ U) ≫ (biprod.fst : S ⊞ U ⟶ S) ≫ eqToHom h1f.symm = 0 := by
        simp
      rw [h0f, Functor.map_zero, comp_zero]
      have h0 : IsZero (fam false).obj₃ := isZero_zero C
      rw [show (fam false).mor₃ = 0 from h0.eq_of_src _ _, comp_zero, comp_zero]
    · rw [biprodIsoBoolPi_hom_π_true]
      have h0t : (biprod.inr : U ⟶ S ⊞ U) ≫ (biprod.snd : S ⊞ U ⟶ U) ≫ eqToHom h1t.symm =
          (𝟙 U : U ⟶ (fam true).obj₁) := by
        change (biprod.inr : U ⟶ S ⊞ U) ≫ biprod.snd ≫ 𝟙 U = 𝟙 U; simp
      have h3t : e3.hom ≫ Pi.π (fun y ↦ (fam y).obj₃) true = (𝟙 W : W ⟶ (fam true).obj₃) :=
        Pi.lift_comp_π _ true
      rw [h0t, Functor.map_id, Category.comp_id, ← Category.assoc e3.hom, h3t]
      exact (Category.id_comp q).symm

private theorem exceptionalSpan_cone_biproduct {E : C} (hE : IsExceptional K E) :
    ∀ (m : ℕ) {r : ℕ} (a : Fin m → ℤ) (b : Fin r → ℤ) (T : Triangle C),
      T ∈ distTriang C →
      T.obj₁ = (⨁ fun i : Fin m ↦ E⟦a i⟧) →
      T.obj₂ = (⨁ fun j : Fin r ↦ E⟦b j⟧) →
      exceptionalSpan E T.obj₃
  | 0, r, a, b, T, hT, h1, h2 => by
    have hf : eqToHom h1.symm ≫ T.mor₁ ≫ eqToHom h2 = 0 :=
      biproduct.hom_ext' _ _ fun i ↦ i.elim0
    have hmor1 : T.mor₁ = 0 := by
      simpa using congrArg (fun g ↦ eqToHom h1 ≫ g ≫ eqToHom h2.symm) hf
    obtain ⟨eBip, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ (rot_of_distTriang T hT)
      (by change -((shiftFunctor C 1).map T.mor₁) = 0; rw [hmor1, Functor.map_zero, neg_zero])
    exact (exceptionalSpan E).prop_of_iso eBip.symm (exceptionalSpan_biprod
      ((exceptionalSpan E).prop_of_iso (eqToIso h2.symm) ⟨r, b, ⟨Iso.refl _⟩⟩)
      ((exceptionalSpan E).le_shift 1 _
        ((exceptionalSpan E).prop_of_iso (eqToIso h1.symm) ⟨0, a, ⟨Iso.refl _⟩⟩)))
  | m' + 1, r, a, b, T, hT, h1, h2 => by
    let U := ⨁ fun i : Fin (m' + 1) ↦ E⟦a i⟧
    let V := ⨁ fun j : Fin r ↦ E⟦b j⟧
    let f : U ⟶ V := eqToHom h1.symm ≫ T.mor₁ ≫ eqToHom h2
    by_cases hf0 : ∀ (i : Fin (m' + 1)) (j : Fin r),
        biproduct.ι (fun i ↦ E⟦a i⟧) i ≫ f ≫ biproduct.π (fun j ↦ E⟦b j⟧) j = 0
    · have hf : f = 0 := biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ by
        simpa using hf0 i j
      have hmor1 : T.mor₁ = 0 := by
        simpa using congrArg (fun g ↦ eqToHom h1 ≫ g ≫ eqToHom h2.symm)
          (show eqToHom h1.symm ≫ T.mor₁ ≫ eqToHom h2 = 0 from hf)
      obtain ⟨eBip, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ (rot_of_distTriang T hT)
        (by change -((shiftFunctor C 1).map T.mor₁) = 0; rw [hmor1, Functor.map_zero, neg_zero])
      exact (exceptionalSpan E).prop_of_iso eBip.symm (exceptionalSpan_biprod
        ((exceptionalSpan E).prop_of_iso (eqToIso h2.symm) ⟨r, b, ⟨Iso.refl _⟩⟩)
        ((exceptionalSpan E).le_shift 1 _
          ((exceptionalSpan E).prop_of_iso (eqToIso h1.symm) ⟨m' + 1, a, ⟨Iso.refl _⟩⟩)))
    · push Not at hf0
      obtain ⟨i₀, j₀, hij⟩ := hf0
      rcases r with _ | r'; · exact j₀.elim0
      let φ : E⟦a i₀⟧ ⟶ E⟦b j₀⟧ :=
        biproduct.ι (fun i ↦ E⟦a i⟧) i₀ ≫ f ≫ biproduct.π (fun j ↦ E⟦b j⟧) j₀
      have hab : a i₀ = b j₀ := by
        by_contra hne; exact hij (hom_shift_eq_zero_of_ne hE hne φ)
      let s := a i₀
      have hs_b : b j₀ = s := hab.symm
      let U' := ⨁ fun i : Fin m' ↦ E⟦a (i₀.succAbove i)⟧
      let V' := ⨁ fun j : Fin r' ↦ E⟦b (j₀.succAbove j)⟧
      let eU0 : U ≅ E⟦s⟧ ⊞ U' := biproductSplitAt (fun i ↦ E⟦a i⟧) i₀
      let eV0 : V ≅ E⟦s⟧ ⊞ V' :=
        biproductSplitAt (fun j ↦ E⟦b j⟧) j₀ ≪≫
          biprod.mapIso (eqToIso (congrArg (E⟦·⟧) hs_b)) (Iso.refl _)
      let g : E⟦s⟧ ⊞ U' ⟶ E⟦s⟧ ⊞ V' := eU0.inv ≫ f ≫ eV0.hom
      let g11 : E⟦s⟧ ⟶ E⟦s⟧ := biprod.inl ≫ g ≫ biprod.fst
      have hg11_ne : g11 ≠ 0 := by
        have hhom_fst : (biproductSplitAt (fun j ↦ E⟦b j⟧) j₀).hom ≫ biprod.fst =
            biproduct.π (fun j ↦ E⟦b j⟧) j₀ :=
          biproduct.hom_ext' _ _ (Fin.succAboveCases j₀ (by simp) fun j ↦ by
            simp [biproduct.ι_π_ne _ (Fin.succAbove_ne j₀ j)])
        have hinl_inv : biprod.inl ≫ (biproductSplitAt (fun i ↦ E⟦a i⟧) i₀).inv =
            biproduct.ι (fun i ↦ E⟦a i⟧) i₀ := by simp
        have hg11_eq : g11 = φ ≫ eqToHom (congrArg (E⟦·⟧) hs_b) := by
          change biprod.inl ≫ ((biproductSplitAt (fun i ↦ E⟦a i⟧) i₀).inv ≫ f ≫
            ((biproductSplitAt (fun j ↦ E⟦b j⟧) j₀).hom ≫
              biprod.map (eqToHom (congrArg (E⟦·⟧) hs_b)) (𝟙 V'))) ≫ biprod.fst = _
          simp only [← Category.assoc, hinl_inv]
          simp only [Category.assoc, biprod.map_fst]
          rw [← Category.assoc _ biprod.fst, hhom_fst]
          simp only [φ, Category.assoc]
        rw [hg11_eq]; intro h0
        exact hij ((cancel_mono (eqToHom (congrArg (E⟦·⟧) hs_b))).mp (h0.trans zero_comp.symm))
      obtain ⟨c11, hc11⟩ := exists_smul_id_of_hom_shift hE s g11
      have hc11_ne : c11 ≠ 0 := fun h0 ↦ hg11_ne (by simp [hc11, h0])
      let g11_inv : E⟦s⟧ ⟶ E⟦s⟧ := c11⁻¹ • 𝟙 (E⟦s⟧)
      have hg11_inv_l : g11_inv ≫ g11 = 𝟙 (E⟦s⟧) := by
        dsimp [g11_inv]; rw [Linear.smul_comp, hc11, Linear.comp_smul, Category.id_comp, smul_smul,
          inv_mul_cancel₀ hc11_ne, one_smul]
      have hg11_inv_r : g11 ≫ g11_inv = 𝟙 (E⟦s⟧) := by
        dsimp [g11_inv]; rw [Linear.comp_smul, hc11, Linear.smul_comp, Category.id_comp, smul_smul,
          inv_mul_cancel₀ hc11_ne, one_smul]
      let eG11 : E⟦s⟧ ≅ E⟦s⟧ := ⟨g11, g11_inv, hg11_inv_r, hg11_inv_l⟩
      let g12 : E⟦s⟧ ⟶ V' := biprod.inl ≫ g ≫ biprod.snd
      let g21 : U' ⟶ E⟦s⟧ := biprod.inr ≫ g ≫ biprod.fst
      let g22 : U' ⟶ V' := biprod.inr ≫ g ≫ biprod.snd
      let f' : U' ⟶ V' := g22 - g21 ≫ g11_inv ≫ g12
      let α : (E⟦s⟧ ⊞ U') ≅ (E⟦s⟧ ⊞ U') :=
        biprodLowerShear (E⟦s⟧) U' (g21 ≫ g11_inv) ≪≫ biprod.mapIso eG11 (Iso.refl _)
      let β : (E⟦s⟧ ⊞ V') ≅ (E⟦s⟧ ⊞ V') := biprodUpperShear (E⟦s⟧) V' (-(g11_inv ≫ g12))
      have hdiag : α.inv ≫ g ≫ β.hom = biprod.map (𝟙 (E⟦s⟧)) f' := by
        have hα1 : biprod.inl ≫ α.inv = g11_inv ≫ biprod.inl := by simp [α, eG11]
        have hα2 : biprod.inr ≫ α.inv = -(g21 ≫ g11_inv ≫ biprod.inl) + biprod.inr := by
          simp [α, eG11]
        have hβ1 : β.hom ≫ biprod.fst = biprod.fst := by
          ext <;> simp [β, Preadditive.add_comp]
        have hβ2 : β.hom ≫ biprod.snd = -(biprod.fst ≫ g11_inv ≫ g12) + biprod.snd := by
          ext <;> simp [β, Preadditive.add_comp]
        have h11 : g11_inv ≫ biprod.inl ≫ g ≫ biprod.fst = 𝟙 (E⟦s⟧) := hg11_inv_l
        have hg21_id : g21 ≫ g11_inv ≫ biprod.inl ≫ g ≫ biprod.fst = g21 := by
          rw [h11, Category.comp_id]
        apply biprod.hom_ext' <;> apply biprod.hom_ext
        · rw [← Category.assoc biprod.inl α.inv, hα1]
          simp only [Category.assoc, hβ1, biprod.inl_map, biprod.inl_fst, Category.id_comp]
          exact hg11_inv_l
        · rw [← Category.assoc biprod.inl α.inv, hα1]
          simp only [Category.assoc, hβ2, biprod.inl_map, biprod.inl_snd, comp_zero,
            Preadditive.comp_add, Preadditive.comp_neg]
          rw [reassoc_of% h11]; exact neg_add_cancel (g11_inv ≫ g12)
        · rw [← Category.assoc biprod.inr α.inv, hα2]
          simp only [Category.assoc, hβ1, biprod.inr_map, biprod.inr_fst, comp_zero,
            Preadditive.add_comp, Preadditive.neg_comp, hg21_id]
          exact neg_add_cancel g21
        · rw [← Category.assoc biprod.inr α.inv, hα2]
          simp only [Category.assoc, hβ2, biprod.inr_map, biprod.inr_snd, Category.comp_id,
            Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg]
          have hcancel : -(g21 ≫ g11_inv ≫ biprod.inl ≫ g ≫ biprod.fst ≫ g11_inv ≫ g12) +
              g21 ≫ g11_inv ≫ (biprod.inl ≫ g ≫ biprod.snd) = 0 := by
            rw [reassoc_of% hg21_id]; exact neg_add_cancel _
          rw [hcancel, neg_zero, zero_add]
          dsimp [f', g21, g22, g12]
          rw [sub_eq_add_neg, add_comm]
          simp only [Category.assoc]
      obtain ⟨W', p', q', hT'⟩ := distinguished_cocone_triangle f'
      have hW'_mem : exceptionalSpan E W' :=
        exceptionalSpan_cone_biproduct hE m' (fun i ↦ a (i₀.succAbove i))
          (fun j ↦ b (j₀.succAbove j)) (Triangle.mk f' p' q') hT' rfl rfl
      have hBipDist := distTriang_biprod_id_left (E⟦s⟧) f' p' q' hT'
      let eLeft : T.obj₁ ≅ E⟦s⟧ ⊞ U' := eqToIso h1 ≪≫ eU0 ≪≫ α
      let eMid : T.obj₂ ≅ E⟦s⟧ ⊞ V' := eqToIso h2 ≪≫ eV0 ≪≫ β
      have hcomm : T.mor₁ ≫ eMid.hom = eLeft.hom ≫ biprod.map (𝟙 (E⟦s⟧)) f' := by
        dsimp [eLeft, eMid, g] at hdiag ⊢
        rw [← hdiag]
        have hf_def : T.mor₁ = eqToHom h1 ≫ f ≫ eqToHom h2.symm := by simp [f]
        rw [hf_def]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Iso.hom_inv_id_assoc]
      let eTri := isoTriangleOfIso₁₂ T _ hT hBipDist eLeft eMid hcomm
      exact (exceptionalSpan E).prop_of_iso (Triangle.π₃.mapIso eTri).symm hW'_mem

/-- For any `K`-exceptional object `E : C`, `exceptionalSpan E` is a triangulated subcategory. -/
theorem IsExceptional.isTriangulated_exceptionalSpan {E : C} (hE : IsExceptional K E) :
    (exceptionalSpan E).IsTriangulated where
  toContainsZero := inferInstance
  toIsStableUnderShift := inferInstance
  ext₂' T hT h1 h3 := by
    rcases h1 with ⟨m, a, ⟨e1⟩⟩
    rcases h3 with ⟨r, b, ⟨e3⟩⟩
    let hrot := inv_rot_of_distTriang T hT
    let U := ⨁ fun j : Fin r ↦ E⟦b j - 1⟧
    let eU : (T.obj₃)⟦(-1 : ℤ)⟧ ≅ U :=
      (shiftFunctor C (-1 : ℤ)).mapIso e3 ≪≫
        (shiftFunctor C (-1 : ℤ)).mapBiproduct (fun j ↦ E⟦b j⟧) ≪≫
        biproduct.mapIso fun j ↦ (shiftFunctorAdd' C (b j) (-1) (b j - 1) (by lia)).symm.app E
    let m0 : U ⟶ T.obj₁ := eU.inv ≫ T.invRotate.mor₁
    have hcomm : (m0 ≫ e1.hom) ≫ e1.inv = m0 := by
      rw [Category.assoc, e1.hom_inv_id, Category.comp_id]
    obtain ⟨W, g, h, hTW⟩ := distinguished_cocone_triangle (m0 ≫ e1.hom)
    let eTri := isoTriangleOfIso₁₂ (Triangle.mk _ g h) T.invRotate hTW hrot eU.symm e1.symm hcomm
    have hW : exceptionalSpan E W :=
      exceptionalSpan_cone_biproduct hE r (fun j ↦ b j - 1) a _ hTW rfl rfl
    exact (exceptionalSpan E).le_isoClosure _ ((exceptionalSpan E).prop_of_iso
      (Triangle.π₃.mapIso eTri) hW)

private theorem exceptionalSpan_of_retract_biproduct {E : C} (hE : IsExceptional K E) :
    ∀ (m : ℕ) (a : Fin m → ℤ) {R : C}, Retract R (⨁ fun i : Fin m ↦ E⟦a i⟧) →
      exceptionalSpan E R
  | 0, _, R, ret => by
    have hri0 : ret.r ≫ ret.i = 0 := biproduct.hom_ext' _ _ fun i ↦ i.elim0
    have hid0 : 𝟙 R = 0 := by
      calc 𝟙 R = (ret.i ≫ ret.r) ≫ (ret.i ≫ ret.r) := by rw [ret.retract, Category.id_comp]
        _ = ret.i ≫ (ret.r ≫ ret.i) ≫ ret.r := by simp only [Category.assoc]
        _ = 0 := by rw [hri0, zero_comp, comp_zero]
    exact (exceptionalSpan E).prop_of_isZero ((IsZero.iff_id_eq_zero R).mpr hid0)
  | m' + 1, a, R, ret => by
    let U := ⨁ fun i : Fin (m' + 1) ↦ E⟦a i⟧
    by_cases h0 : ∀ (i j : Fin (m' + 1)),
        biproduct.ι (fun k ↦ E⟦a k⟧) i ≫ ret.r ≫ ret.i ≫ biproduct.π (fun k ↦ E⟦a k⟧) j = 0
    · have hri0 : ret.r ≫ ret.i = 0 := biproduct.hom_ext' _ _ fun i ↦
        biproduct.hom_ext _ _ fun j ↦ by simpa using h0 i j
      have hid0 : 𝟙 R = 0 := by
        calc 𝟙 R = (ret.i ≫ ret.r) ≫ (ret.i ≫ ret.r) := by rw [ret.retract, Category.id_comp]
          _ = ret.i ≫ (ret.r ≫ ret.i) ≫ ret.r := by simp only [Category.assoc]
          _ = 0 := by rw [hri0, zero_comp, comp_zero]
      exact (exceptionalSpan E).prop_of_isZero ((IsZero.iff_id_eq_zero R).mpr hid0)
    · push Not at h0
      obtain ⟨i₀, j₀, hij⟩ := h0
      let φ : E⟦a i₀⟧ ⟶ E⟦a j₀⟧ :=
        biproduct.ι (fun k ↦ E⟦a k⟧) i₀ ≫ ret.r ≫ ret.i ≫ biproduct.π (fun k ↦ E⟦a k⟧) j₀
      have hab : a i₀ = a j₀ := by
        by_contra hne; exact hij (hom_shift_eq_zero_of_ne hE hne φ)
      let s := a i₀
      let q : E⟦s⟧ ⟶ R := biproduct.ι (fun k ↦ E⟦a k⟧) i₀ ≫ ret.r
      let p0 : R ⟶ E⟦s⟧ :=
        ret.i ≫ biproduct.π (fun k ↦ E⟦a k⟧) j₀ ≫ eqToHom (congrArg (E⟦·⟧) hab.symm)
      have hqp0_ne : q ≫ p0 ≠ 0 := fun h0 ↦
        hij ((cancel_mono (eqToHom (congrArg (E⟦·⟧) hab.symm))).mp
          (by simpa [q, p0, φ, Category.assoc] using h0))
      obtain ⟨c, hc⟩ := exists_smul_id_of_hom_shift hE s (q ≫ p0)
      have hc0 : c ≠ 0 := fun h ↦ hqp0_ne (by simp [hc, h])
      let p : R ⟶ E⟦s⟧ := c⁻¹ • p0
      have hqp : q ≫ p = 𝟙 (E⟦s⟧) := by
        dsimp [p]; rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      obtain ⟨R', gR, hR, hTR⟩ := distinguished_cocone_triangle q
      have hR0 : hR = 0 := by
        have hmono : Mono ((shiftFunctor C (1 : ℤ)).map q) :=
          ⟨fun u v huv ↦ by
            have := huv =≫ (shiftFunctor C (1 : ℤ)).map p
            simpa only [Category.assoc, ← Functor.map_comp, hqp, Functor.map_id,
              Category.comp_id] using this⟩
        exact (cancel_mono ((shiftFunctor C (1 : ℤ)).map q)).mp
          ((comp_distTriang_mor_zero₃₁ _ hTR).trans zero_comp.symm)
      obtain ⟨eSplitR0, hinlR0, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ hTR hR0
      let eSplitR : R ≅ E⟦s⟧ ⊞ R' := eSplitR0
      have hinlR : q ≫ eSplitR.hom = biprod.inl := hinlR0
      let U' := ⨁ fun k : Fin m' ↦ E⟦a (i₀.succAbove k)⟧
      let eU : U ≅ E⟦s⟧ ⊞ U' := biproductSplitAt (fun k ↦ E⟦a k⟧) i₀
      have hq_inl : biprod.inl ≫ eU.inv ≫ ret.r = q := by
        rw [← Category.assoc, biproductSplitAt_inv, biprod.inl_desc]
      let i' : R' ⟶ U' :=
        biprod.inr ≫ eSplitR.inv ≫ (𝟙 R - p ≫ q) ≫ ret.i ≫ eU.hom ≫ biprod.snd
      let r' : U' ⟶ R' := biprod.inr ≫ eU.inv ≫ ret.r ≫ eSplitR.hom ≫ biprod.snd
      have hret' : i' ≫ r' = 𝟙 R' := by
        have hinl_snd : q ≫ eSplitR.hom ≫ biprod.snd = 0 := by
          rw [← Category.assoc, hinlR]; exact biprod.inl_snd
        have hmiddle : ret.i ≫ eU.hom ≫ biprod.snd ≫ biprod.inr ≫ eU.inv ≫ ret.r =
            𝟙 R - ret.i ≫ eU.hom ≫ biprod.fst ≫ q := by
          have hsum : biprod.snd ≫ biprod.inr =
              𝟙 (E⟦s⟧ ⊞ U') - biprod.fst ≫ biprod.inl := eq_sub_of_add_eq' biprod.total
          calc ret.i ≫ eU.hom ≫ biprod.snd ≫ biprod.inr ≫ eU.inv ≫ ret.r
              = ret.i ≫ eU.hom ≫ (biprod.snd ≫ biprod.inr) ≫ eU.inv ≫ ret.r := by
                simp only [Category.assoc]
            _ = ret.i ≫ eU.hom ≫ (𝟙 _ - biprod.fst ≫ biprod.inl) ≫ eU.inv ≫ ret.r := by rw [hsum]
            _ = ret.i ≫ eU.hom ≫ eU.inv ≫ ret.r -
                ret.i ≫ eU.hom ≫ biprod.fst ≫ (biprod.inl ≫ eU.inv ≫ ret.r) := by
                simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp,
                  Category.assoc]
            _ = 𝟙 R - ret.i ≫ eU.hom ≫ biprod.fst ≫ q := by
                rw [eU.hom_inv_id_assoc, ret.retract, hq_inl]
        have hid_split : (𝟙 R - p ≫ q) ≫
            (ret.i ≫ eU.hom ≫ biprod.snd ≫ biprod.inr ≫ eU.inv ≫ ret.r) ≫
              (eSplitR.hom ≫ biprod.snd) = eSplitR.hom ≫ biprod.snd := by
          rw [hmiddle]
          simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
            hinl_snd, comp_zero, sub_zero]
        calc i' ≫ r'
            = biprod.inr ≫ eSplitR.inv ≫
                ((𝟙 R - p ≫ q) ≫ (ret.i ≫ eU.hom ≫ biprod.snd ≫ biprod.inr ≫ eU.inv ≫ ret.r) ≫
                  (eSplitR.hom ≫ biprod.snd)) := by
              dsimp [i', r']; simp only [Category.assoc]
          _ = biprod.inr ≫ eSplitR.inv ≫ eSplitR.hom ≫ biprod.snd := by rw [hid_split]
          _ = 𝟙 R' := by rw [eSplitR.inv_hom_id_assoc, biprod.inr_snd]
      have hR'_mem : exceptionalSpan E R' :=
        exceptionalSpan_of_retract_biproduct hE m' (fun k ↦ a (i₀.succAbove k)) ⟨i', r', hret'⟩
      exact (exceptionalSpan E).prop_of_iso eSplitR.symm
        (exceptionalSpan_biprod (mem_exceptionalSpan_shift_self E s) hR'_mem)

/-- For any `K`-exceptional object `E : C`, `exceptionalSpan E` is stable under retracts. -/
theorem IsExceptional.isStableUnderRetracts_exceptionalSpan {E : C} (hE : IsExceptional K E) :
    (exceptionalSpan E).IsStableUnderRetracts where
  of_retract {_ _} ret := fun ⟨m, a, ⟨eU⟩⟩ ↦ exceptionalSpan_of_retract_biproduct hE m a
    { i := ret.i ≫ eU.hom, r := eU.inv ≫ ret.r
      retract := by rw [Category.assoc, Iso.hom_inv_id_assoc, ret.retract] }

/-- For any `K`-exceptional object `E : C`, `exceptionalSpan E` is a thick subcategory. -/
theorem IsExceptional.isThick_exceptionalSpan {E : C} (hE : IsExceptional K E) :
    (exceptionalSpan E).IsThick :=
  have _ := hE.isTriangulated_exceptionalSpan
  have _ := hE.isStableUnderRetracts_exceptionalSpan
  ⟨⟩

/-- Characterization of `(exceptionalSpan E).rightOrthogonal`: `Y ∈ (exceptionalSpan E)⊥` iff
`Hom(E⟦n⟧, Y) = 0` for all `n : ℤ`. -/
theorem mem_rightOrthogonal_exceptionalSpan_iff (E Y : C) :
    (exceptionalSpan E).rightOrthogonal Y ↔ ∀ n : ℤ, Subsingleton (E⟦n⟧ ⟶ Y) :=
  ⟨fun hY n ↦ subsingleton_of_forall_eq 0 fun f ↦ hY f (mem_exceptionalSpan_shift_self E n),
   fun hY _ f ⟨_, d, ⟨eZ⟩⟩ ↦ (cancel_epi eZ.inv).mp <| by
     rw [comp_zero]; exact biproduct.hom_ext' _ _ fun i ↦ by
       rw [comp_zero]; exact (hY (d i)).elim _ 0⟩

/-- Characterization of `(exceptionalSpan E).leftOrthogonal`: `X ∈ ⊥(exceptionalSpan E)` iff
`Hom(X, E⟦n⟧) = 0` for all `n : ℤ`. -/
theorem mem_leftOrthogonal_exceptionalSpan_iff (E X : C) :
    (exceptionalSpan E).leftOrthogonal X ↔ ∀ n : ℤ, Subsingleton (X ⟶ E⟦n⟧) :=
  ⟨fun hX n ↦ subsingleton_of_forall_eq 0 fun f ↦ hX f (mem_exceptionalSpan_shift_self E n),
   fun hX _ f ⟨_, d, ⟨eZ⟩⟩ ↦ (cancel_mono eZ.hom).mp <| by
     rw [zero_comp]; exact biproduct.hom_ext _ _ fun i ↦ by
       rw [zero_comp]; exact (hX (d i)).elim _ 0⟩

private noncomputable def shiftHomLinearEquivLeft (E X : C) (n : ℤ) :
    (E⟦n⟧ ⟶ X) ≃ₗ[K] (E ⟶ X⟦-n⟧) :=
  ((shiftFunctor C (-n)).homLinearEquiv K (E⟦n⟧) X).trans
    (Linear.homCongr K ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app E) (Iso.refl _))

private lemma mkIdx_cast_eq_self {Idx : Type} {S : Finset ℤ}
    {V : ℤ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    (idxN : Idx → S) (idxJ : (p : Idx) → Fin (Module.finrank K (V (idxN p).1)))
    (mkIdx : (s : S) → Fin (Module.finrank K (V s.1)) → Idx)
    (hmksurj : ∀ p, mkIdx (idxN p) (idxJ p) = p)
    {s₁ s₂ : S} (h : s₁ = s₂) (p : Idx) (hp : idxN p = s₁) :
    mkIdx s₂ ⟨(idxJ p).1, by subst hp; subst h; exact (idxJ p).2⟩ = p := by
  subst hp; subst h
  convert hmksurj p using 2

private theorem basisSum_coeff_eq_zero {Idx : Type} [Fintype Idx] {S : Finset ℤ}
    {V : ℤ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    (idxN : Idx → S) (idxJ : (p : Idx) → Fin (Module.finrank K (V (idxN p).1)))
    (mkIdx : (s : S) → Fin (Module.finrank K (V s.1)) → Idx)
    (hmkinj : ∀ s j₁ j₂, mkIdx s j₁ = mkIdx s j₂ → j₁ = j₂)
    (hmksurj : ∀ p, mkIdx (idxN p) (idxJ p) = p)
    (b : (n : ℤ) → Module.Basis (Fin (Module.finrank K (V n))) K (V n))
    (m : ℤ) (coeff : Idx → K) (term : Idx → V m)
    (hterm_zero : ∀ p, (idxN p).1 ≠ m → term p = 0)
    (hterm_eq : ∀ (hm : m ∈ S) (j : Fin (Module.finrank K (V m))),
      term (mkIdx ⟨m, hm⟩ j) = coeff (mkIdx ⟨m, hm⟩ j) • b m j)
    (hsum : ∑ p : Idx, term p = 0) (p : Idx) (hp : (idxN p).1 = m) :
    coeff p = 0 := by
  have hmS : m ∈ S := hp ▸ (idxN p).2
  let ns : S := ⟨m, hmS⟩
  have hsub : ∑ j : Fin (Module.finrank K (V m)), coeff (mkIdx ns j) • b m j = 0 := by
    have h1 : ∑ j : Fin (Module.finrank K (V m)), term (mkIdx ns j) = 0 := by
      rw [← hsum]
      refine Finset.sum_bij_ne_zero (fun j _ _ ↦ mkIdx ns j) (fun _ _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ _ _ heq ↦ hmkinj ns _ _ heq) (fun q _ hq_ne ↦ ?_) (fun _ _ _ ↦ rfl)
      have hqm : (idxN q).1 = m := by by_contra hne; exact hq_ne (hterm_zero q hne)
      have hqns : idxN q = ns := Subtype.ext hqm
      let jq : Fin (Module.finrank K (V m)) :=
        ⟨(idxJ q).1, by rw [← hqm]; exact (idxJ q).2⟩
      have hqeq : mkIdx ns jq = q :=
        mkIdx_cast_eq_self (K := K) idxN idxJ mkIdx hmksurj hqns q rfl
      refine ⟨jq, Finset.mem_univ _, ?_, hqeq⟩
      rw [hqeq]; exact hq_ne
    exact (Finset.sum_congr rfl fun j _ ↦ (hterm_eq hmS j).symm).trans h1
  have hcz : ∀ j, coeff (mkIdx ns j) = 0 := fun j ↦ by
    simpa [map_sum, map_smul, (b m).repr_self, Finsupp.single_apply] using
      congrArg (fun x ↦ (b m).repr x j) hsub
  have hpns : idxN p = ns := Subtype.ext hp
  let jp : Fin (Module.finrank K (V m)) := ⟨(idxJ p).1, by rw [← hp]; exact (idxJ p).2⟩
  have hpmk : mkIdx ns jp = p :=
    mkIdx_cast_eq_self (K := K) idxN idxJ mkIdx hmksurj hpns p rfl
  rw [← hpmk]; exact hcz jp

/-- **Right admissibility of an exceptional object** (Huybrechts): if `E` is
`K`-exceptional and `Hom(E, X⟦n⟧)` is finite-dimensional over `K` for all `n : ℤ` and nonzero for
only finitely many `n : ℤ`, then `exceptionalSpan E` is right-admissible. -/
theorem IsExceptional.isRightAdmissible_exceptionalSpan {E : C} (hE : IsExceptional K E)
    (hfin : ∀ X : C, (∀ n : ℤ, FiniteDimensional K (E ⟶ X⟦n⟧)) ∧
      {n : ℤ | ¬ Subsingleton (E ⟶ X⟦n⟧)}.Finite) :
    (exceptionalSpan E).IsRightAdmissible := by
  have _ : (exceptionalSpan E).IsTriangulated := hE.isTriangulated_exceptionalSpan
  rw [ObjectProperty.isRightAdmissible_iff_isSemiorthogonalDecomposition]
  refine { exists_distTriang := fun X ↦ ?_ }
  have hSfin : {n : ℤ | ¬ Subsingleton (E⟦n⟧ ⟶ X)}.Finite :=
    ((hfin X).2.image Neg.neg).subset fun n hn ↦
      ⟨-n, fun _ ↦ hn (shiftHomLinearEquivLeft (K := K) E X n).toEquiv.subsingleton, neg_neg n⟩
  have hdim : ∀ n : ℤ, FiniteDimensional K (E⟦n⟧ ⟶ X) := fun n ↦
    have _ := (hfin X).1 (-n); Module.Finite.equiv (shiftHomLinearEquivLeft (K := K) E X n).symm
  let S : Finset ℤ := hSfin.toFinset
  let b (n : ℤ) := Module.finBasis K (E⟦n⟧ ⟶ X)
  let Idx := Σ n : S, Fin (Module.finrank K (E⟦n.1⟧ ⟶ X))
  let F0 : Idx → C := fun p ↦ E⟦p.1.1⟧
  let ev : ⨁ F0 ⟶ X := biproduct.desc fun p ↦ b p.1.1 p.2
  have hev_bij : ∀ m : ℤ, Function.Bijective (fun g : E⟦m⟧ ⟶ ⨁ F0 ↦ g ≫ ev) := fun m ↦ by
    refine ⟨(injective_iff_map_eq_zero (Linear.rightComp K (E⟦m⟧) ev)).mpr fun h hzero ↦ ?_,
      fun f ↦ ?_⟩
    · change h ≫ ev = 0 at hzero
      have hcoeff : ∀ p : Idx, ∃ c : K, h ≫ biproduct.π F0 p =
          if hm : m = p.1.1 then c • eqToHom (congrArg (E⟦·⟧) hm) else 0 := fun p ↦ by
        by_cases hm : m = p.1.1
        · obtain ⟨c, hc⟩ := exists_smul_id_of_hom_shift hE m
            (h ≫ biproduct.π F0 p ≫ eqToHom (congrArg (E⟦·⟧) hm.symm))
          exact ⟨c, by simp only [hm, ↓reduceDIte]; exact (cancel_mono
            (eqToHom (congrArg (E⟦·⟧) hm.symm))).mp (by simpa [Category.assoc] using hc)⟩
        · exact ⟨0, by simp only [hm, ↓reduceDIte]; exact hom_shift_eq_zero_of_ne hE hm _⟩
      choose coeff hcoeff_eq using hcoeff
      have hsum1 : ∑ p : Idx, (h ≫ biproduct.π F0 p) ≫ b p.1.1 p.2 = 0 := by
        have hid : h = ∑ p : Idx, (h ≫ biproduct.π F0 p) ≫ biproduct.ι F0 p := by
          conv_lhs => rw [← Category.comp_id h, ← biproduct.total]
          rw [Preadditive.comp_sum]; simp only [Category.assoc]
        rw [hid, Preadditive.sum_comp] at hzero
        exact (Finset.sum_congr rfl fun p _ ↦ by simp [ev]).trans hzero
      refine biproduct.hom_ext _ _ fun p ↦ ?_
      rw [zero_comp, hcoeff_eq p]
      by_cases hm : m = p.1.1
      · have hcz := basisSum_coeff_eq_zero (K := K) (V := fun n ↦ E⟦n⟧ ⟶ X) Sigma.fst Sigma.snd
          Sigma.mk (fun _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          (fun _ ↦ rfl) b m coeff (fun q ↦ (h ≫ biproduct.π F0 q) ≫ b q.1.1 q.2)
          (fun q hne ↦ by rw [hcoeff_eq q]; simp [Ne.symm hne])
          (fun hmS j ↦ by
            have hπ : h ≫ biproduct.π F0 ⟨⟨m, hmS⟩, j⟩ = coeff ⟨⟨m, hmS⟩, j⟩ • 𝟙 (E⟦m⟧) := by
              rw [hcoeff_eq ⟨⟨m, hmS⟩, j⟩]; simp
            rw [hπ, Linear.smul_comp, Category.id_comp]) hsum1 p hm.symm
        simp [hm, hcz]
      · simp [hm]
    · by_cases hn : m ∈ S
      · refine ⟨∑ j, ((b m).repr f j) • biproduct.ι F0 ⟨⟨m, hn⟩, j⟩, ?_⟩
        dsimp only; rw [Preadditive.sum_comp]
        have hterm : ∀ j, (((b m).repr f j) • biproduct.ι F0 ⟨⟨m, hn⟩, j⟩) ≫ ev =
            ((b m).repr f j) • b m j := fun j ↦ by
          rw [Linear.smul_comp]; congr 1
          exact biproduct.ι_desc (fun p : Idx ↦ b p.1.1 p.2) ⟨⟨m, hn⟩, j⟩
        simp_rw [hterm]; exact (b m).sum_repr f
      · have hsub : Subsingleton (E⟦m⟧ ⟶ X) := by
          by_contra hns; exact hn (hSfin.mem_toFinset.mpr hns)
        exact ⟨0, zero_comp.trans (hsub.elim 0 f)⟩
  obtain ⟨W, g, h, hTW⟩ := distinguished_cocone_triangle ev
  refine ⟨⨁ F0, W, ev, g, h, mem_exceptionalSpan_biproduct E (fun p : Idx ↦ p.1.1),
    ObjectProperty.rightOrthogonal_obj₃_of_bijective (exceptionalSpan E) (Triangle.mk ev g h) hTW
      fun Z ⟨k, d, ⟨eZ⟩⟩ ↦ ⟨fun u₁ u₂ hu ↦ (cancel_epi eZ.inv).mp <| biproduct.hom_ext' _ _ fun i ↦
        (hev_bij (d i)).1 (by
          dsimp only [Triangle.mk_mor₁] at hu
          simpa only [Category.assoc] using
            congrArg (fun x ↦ biproduct.ι (fun j ↦ E⟦d j⟧) i ≫ eZ.inv ≫ x) hu),
      fun v ↦ ?_⟩, hTW⟩
  choose g_i hg_i using fun i : Fin k ↦
    (hev_bij (d i)).2 (biproduct.ι (fun j ↦ E⟦d j⟧) i ≫ eZ.inv ≫ v)
  refine ⟨eZ.hom ≫ biproduct.desc g_i, (cancel_epi eZ.inv).mp <| biproduct.hom_ext' _ _ fun i ↦ ?_⟩
  dsimp only [Triangle.mk_mor₁]; simp only [Category.assoc, Iso.inv_hom_id_assoc,
    biproduct.ι_desc_assoc, hg_i i]

/-- **Left admissibility of an exceptional object**: if `E` is `K`-exceptional and `Hom(X, E⟦n⟧)`
is finite-dimensional over `K` for all `n : ℤ` and nonzero for only finitely many `n : ℤ`, then
`exceptionalSpan E` is left-admissible. -/
theorem IsExceptional.isLeftAdmissible_exceptionalSpan {E : C} (hE : IsExceptional K E)
    (hfin : ∀ X : C, (∀ n : ℤ, FiniteDimensional K (X ⟶ E⟦n⟧)) ∧
      {n : ℤ | ¬ Subsingleton (X ⟶ E⟦n⟧)}.Finite) :
    (exceptionalSpan E).IsLeftAdmissible := by
  have _ : (exceptionalSpan E).IsTriangulated := hE.isTriangulated_exceptionalSpan
  rw [ObjectProperty.isLeftAdmissible_iff_isSemiorthogonalDecomposition]
  refine { exists_distTriang := fun X ↦ ?_ }
  have hSfin : {n : ℤ | ¬ Subsingleton (X ⟶ E⟦n⟧)}.Finite := (hfin X).2
  have hdim : ∀ n : ℤ, FiniteDimensional K (X ⟶ E⟦n⟧) := (hfin X).1
  let S : Finset ℤ := hSfin.toFinset
  let b (n : ℤ) := Module.finBasis K (X ⟶ E⟦n⟧)
  let Idx := Σ n : S, Fin (Module.finrank K (X ⟶ E⟦n.1⟧))
  let F0 : Idx → C := fun p ↦ E⟦p.1.1⟧
  let coev : X ⟶ ⨁ F0 := biproduct.lift fun p ↦ b p.1.1 p.2
  have hcoev_bij : ∀ m : ℤ, Function.Bijective (fun g : ⨁ F0 ⟶ E⟦m⟧ ↦ coev ≫ g) := fun m ↦ by
    refine ⟨(injective_iff_map_eq_zero (Linear.leftComp K (E⟦m⟧) coev)).mpr fun h hzero ↦ ?_,
      fun f ↦ ?_⟩
    · change coev ≫ h = 0 at hzero
      have hcoeff : ∀ p : Idx, ∃ c : K, biproduct.ι F0 p ≫ h =
          if hm : p.1.1 = m then c • eqToHom (congrArg (E⟦·⟧) hm) else 0 := fun p ↦ by
        by_cases hm : p.1.1 = m
        · obtain ⟨c, hc⟩ := exists_smul_id_of_hom_shift hE p.1.1
            (biproduct.ι F0 p ≫ h ≫ eqToHom (congrArg (E⟦·⟧) hm.symm))
          exact ⟨c, by simp only [hm, ↓reduceDIte]; exact (cancel_mono
            (eqToHom (congrArg (E⟦·⟧) hm.symm))).mp (by simpa [Category.assoc] using hc)⟩
        · exact ⟨0, by simp only [hm, ↓reduceDIte]; exact hom_shift_eq_zero_of_ne hE hm _⟩
      choose coeff hcoeff_eq using hcoeff
      have hsum1 : ∑ p : Idx, b p.1.1 p.2 ≫ (biproduct.ι F0 p ≫ h) = 0 := by
        have hid : h = ∑ p : Idx, biproduct.π F0 p ≫ (biproduct.ι F0 p ≫ h) := by
          conv_lhs => rw [← Category.id_comp h, ← biproduct.total]
          rw [Preadditive.sum_comp]; simp only [Category.assoc]
        rw [hid, Preadditive.comp_sum] at hzero
        exact (Finset.sum_congr rfl fun p _ ↦ by simp [coev]).trans hzero
      refine biproduct.hom_ext' _ _ fun p ↦ ?_
      rw [comp_zero, hcoeff_eq p]
      by_cases hm : p.1.1 = m
      · have hcz := basisSum_coeff_eq_zero (K := K) (V := fun n ↦ X ⟶ E⟦n⟧) Sigma.fst Sigma.snd
          Sigma.mk (fun _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          (fun _ ↦ rfl) b m coeff (fun q ↦ b q.1.1 q.2 ≫ (biproduct.ι F0 q ≫ h))
          (fun q hne ↦ by rw [hcoeff_eq q]; simp [hne])
          (fun hmS j ↦ by
            have hι : biproduct.ι F0 ⟨⟨m, hmS⟩, j⟩ ≫ h = coeff ⟨⟨m, hmS⟩, j⟩ • 𝟙 (E⟦m⟧) := by
              rw [hcoeff_eq ⟨⟨m, hmS⟩, j⟩]; simp
            rw [hι, Linear.comp_smul, Category.comp_id]) hsum1 p hm
        simp [hm, hcz]
      · simp [hm]
    · by_cases hn : m ∈ S
      · refine ⟨∑ j, ((b m).repr f j) • biproduct.π F0 ⟨⟨m, hn⟩, j⟩, ?_⟩
        dsimp only; rw [Preadditive.comp_sum]
        have hterm : ∀ j, coev ≫ (((b m).repr f j) • biproduct.π F0 ⟨⟨m, hn⟩, j⟩) =
            ((b m).repr f j) • b m j := fun j ↦ by
          rw [Linear.comp_smul]; congr 1
          exact biproduct.lift_π (fun p : Idx ↦ b p.1.1 p.2) ⟨⟨m, hn⟩, j⟩
        simp_rw [hterm]; exact (b m).sum_repr f
      · have hsub : Subsingleton (X ⟶ E⟦m⟧) := by
          by_contra hns; exact hn (hSfin.mem_toFinset.mpr hns)
        exact ⟨0, comp_zero.trans (hsub.elim 0 f)⟩
  obtain ⟨W, f, g, hTW⟩ := distinguished_cocone_triangle₁ coev
  refine ⟨W, ⨁ F0, f, coev, g,
    ObjectProperty.leftOrthogonal_obj₁_of_bijective (exceptionalSpan E) (Triangle.mk f coev g) hTW
      fun Z ⟨k, d, ⟨eZ⟩⟩ ↦ ⟨fun u₁ u₂ hu ↦ (cancel_mono eZ.hom).mp <| biproduct.hom_ext _ _ fun i ↦
        (hcoev_bij (d i)).1 (by
          dsimp only [Triangle.mk_mor₂] at hu
          simpa only [Category.assoc] using
            congrArg (fun x ↦ x ≫ eZ.hom ≫ biproduct.π (fun j ↦ E⟦d j⟧) i) hu),
      fun v ↦ ?_⟩, mem_exceptionalSpan_biproduct E (fun p : Idx ↦ p.1.1), hTW⟩
  choose g_i hg_i using fun i : Fin k ↦
    (hcoev_bij (d i)).2 (v ≫ eZ.hom ≫ biproduct.π (fun j ↦ E⟦d j⟧) i)
  refine ⟨biproduct.lift g_i ≫ eZ.inv, (cancel_mono eZ.hom).mp <| biproduct.hom_ext _ _ fun i ↦ ?_⟩
  dsimp only [Triangle.mk_mor₂]; simp only [Category.assoc, Iso.inv_hom_id_assoc,
    biproduct.lift_π, hg_i i]

/-- **Two-sided admissibility of an exceptional object**: when both right and left shifted Hom
finiteness hold, `exceptionalSpan E` is two-sided admissible. -/
theorem IsExceptional.isTwoSidedAdmissible_exceptionalSpan {E : C} (hE : IsExceptional K E)
    (hfinR : ∀ X : C, (∀ n : ℤ, FiniteDimensional K (E ⟶ X⟦n⟧)) ∧
      {n : ℤ | ¬ Subsingleton (E ⟶ X⟦n⟧)}.Finite)
    (hfinL : ∀ X : C, (∀ n : ℤ, FiniteDimensional K (X ⟶ E⟦n⟧)) ∧
      {n : ℤ | ¬ Subsingleton (X ⟶ E⟦n⟧)}.Finite) :
    (exceptionalSpan E).IsTwoSidedAdmissible :=
  have _ := hE.isRightAdmissible_exceptionalSpan hfinR
  have _ := hE.isLeftAdmissible_exceptionalSpan hfinL
  ⟨⟩

/-- In the presence of a Serre functor `S : SerreFunctor K C`, right Hom-finiteness
alone implies two-sided admissibility of `exceptionalSpan E`. -/
theorem IsExceptional.isTwoSidedAdmissible_exceptionalSpan_of_serreFunctor
    (S : SerreFunctor K C) {E : C} (hE : IsExceptional K E)
    (hfinR : ∀ X : C, (∀ n : ℤ, FiniteDimensional K (E ⟶ X⟦n⟧)) ∧
      {n : ℤ | ¬ Subsingleton (E ⟶ X⟦n⟧)}.Finite) :
    (exceptionalSpan E).IsTwoSidedAdmissible := by
  refine hE.isTwoSidedAdmissible_exceptionalSpan hfinR fun X ↦ ⟨fun n ↦ S.finiteDimensional_hom X _,
    ((hfinR (S.functor.obj X)).2.image Neg.neg).subset fun n hn ↦ ⟨-n, fun hsub ↦ hn ?_, neg_neg n⟩⟩
  have h1 : Subsingleton (E⟦n⟧ ⟶ S.functor.obj X) :=
    (shiftHomLinearEquivLeft (K := K) E (S.functor.obj X) n).toEquiv.subsingleton
  exact (S.subsingleton_hom_iff X (E⟦n⟧)).mpr h1

/-- Any two nonzero objects `U, V` in `exceptionalSpan E` admit a nonzero shifted morphism
`U ⟶ V⟦n⟧`. -/
theorem IsExceptional.exists_ne_zero_hom_shift_of_mem_exceptionalSpan {E U V : C}
    (hE : IsExceptional K E) (hU : exceptionalSpan E U) (hV : exceptionalSpan E V)
    (hU0 : ¬ IsZero U) (hV0 : ¬ IsZero V) :
    ∃ n : ℤ, ¬ Subsingleton (U ⟶ V⟦n⟧) := by
  rcases hU with ⟨m, a, ⟨eU⟩⟩
  rcases hV with ⟨r, b, ⟨eV⟩⟩
  rcases m with _ | m'
  · exact False.elim (hU0 ((isZero_biproduct_fin_zero _).of_iso eU))
  rcases r with _ | r'
  · exact False.elim (hV0 ((isZero_biproduct_fin_zero _).of_iso eV))
  let n : ℤ := a 0 - b 0
  refine ⟨n, fun hsub ↦ ?_⟩
  let eSh : E⟦a 0⟧ ≅ (E⟦b 0⟧)⟦n⟧ := (shiftFunctorAdd' C (b 0) n (a 0) (by lia)).app E
  let p : U ⟶ E⟦a 0⟧ := eU.hom ≫ biproduct.π (fun i ↦ E⟦a i⟧) 0
  let ιp : E⟦a 0⟧ ⟶ U := biproduct.ι (fun i ↦ E⟦a i⟧) 0 ≫ eU.inv
  let q : (E⟦b 0⟧)⟦n⟧ ⟶ V⟦n⟧ :=
    (shiftFunctor C n).map (biproduct.ι (fun j ↦ E⟦b j⟧) 0 ≫ eV.inv)
  let πq : V⟦n⟧ ⟶ (E⟦b 0⟧)⟦n⟧ :=
    (shiftFunctor C n).map (eV.hom ≫ biproduct.π (fun j ↦ E⟦b j⟧) 0)
  have hcomp_id : ιp ≫ (p ≫ eSh.hom ≫ q) ≫ πq ≫ eSh.inv = 𝟙 (E⟦a 0⟧) := by
    have hp : ιp ≫ p = 𝟙 (E⟦a 0⟧) := by
      dsimp [ιp, p]; rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
    have hq : q ≫ πq = 𝟙 ((E⟦b 0⟧)⟦n⟧) := by
      dsimp [q, πq]; rw [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
        biproduct.ι_π_self, Functor.map_id]
    calc ιp ≫ (p ≫ eSh.hom ≫ q) ≫ πq ≫ eSh.inv
        = (ιp ≫ p) ≫ eSh.hom ≫ (q ≫ πq) ≫ eSh.inv := by simp only [Category.assoc]
      _ = 𝟙 (E⟦a 0⟧) := by rw [hp, hq, Category.id_comp, Category.id_comp, eSh.hom_inv_id]
  have hzero : p ≫ eSh.hom ≫ q = 0 := hsub.elim _ 0
  rw [hzero, zero_comp, comp_zero] at hcomp_id
  exact (hE.shift (a 0)).not_isZero ((IsZero.iff_id_eq_zero _).mpr hcomp_id.symm)

/-- **Properness criterion I** for `exceptionalSpan E`: if there exists a nonzero object `F : C`
with `Hom(E, F⟦n⟧) = 0` for all `n : ℤ`, then `exceptionalSpan E` is proper and nonzero. -/
theorem IsExceptional.isProperNonzero_exceptionalSpan_of_rightOrthogonal {E F : C}
    (hE : IsExceptional K E) (hF0 : ¬ IsZero F) (horth : ∀ n : ℤ, Subsingleton (E ⟶ F⟦n⟧)) :
    (exceptionalSpan E).IsProperNonzero := by
  refine ⟨⟨E, mem_exceptionalSpan_self E, hE.not_isZero⟩, F, fun hF_mem ↦ ?_⟩
  have hF_orth : (exceptionalSpan E).rightOrthogonal F := by
    rw [mem_rightOrthogonal_exceptionalSpan_iff]; intro n
    have _ := horth (-n); exact (shiftHomLinearEquivLeft (K := K) E F n).toEquiv.subsingleton
  exact hF0 ((IsZero.iff_id_eq_zero F).mpr (hF_orth (𝟙 F) hF_mem))

/-- Any 2-term `K`-exceptional collection `![E₁, E₂]` forces `exceptionalSpan E₂` to be proper and
nonzero (`E₁ ∈ (exceptionalSpan E₂)⊥` is nonzero). -/
theorem IsExceptionalCollection.isProperNonzero_exceptionalSpan_snd {E₁ E₂ : C}
    (hcol : IsExceptionalCollection K ![E₁, E₂]) :
    (exceptionalSpan E₂).IsProperNonzero :=
  (hcol.1 1).isProperNonzero_exceptionalSpan_of_rightOrthogonal (hcol.1 0).not_isZero
    fun n ↦ hcol.2 (i := 0) (j := 1) (by decide) n

/-- **Properness criterion II** for `exceptionalSpan E`: if `C` contains two nonzero objects
`F₁, F₂` that are mutually shift-orthogonal (`∀ n : ℤ, Subsingleton (F₁ ⟶ F₂⟦n⟧)`), then for every
`K`-exceptional object `E : C`, `exceptionalSpan E` is proper and nonzero. -/
theorem IsExceptional.isProperNonzero_exceptionalSpan_of_orthogonal_pair {E F₁ F₂ : C}
    (hE : IsExceptional K E) (hF₁ : ¬ IsZero F₁) (hF₂ : ¬ IsZero F₂)
    (horth : ∀ n : ℤ, Subsingleton (F₁ ⟶ F₂⟦n⟧)) :
    (exceptionalSpan E).IsProperNonzero := by
  refine ⟨⟨E, mem_exceptionalSpan_self E, hE.not_isZero⟩, ?_⟩
  by_contra hall; push Not at hall
  obtain ⟨n, hn⟩ := hE.exists_ne_zero_hom_shift_of_mem_exceptionalSpan (hall F₁) (hall F₂) hF₁ hF₂
  exact hn (horth n)

end ExceptionalSpanSection

end CategoryTheory.Triangulated
