module

public import PaperLib.CategoryTheory.Triangulated.Semiorthogonal
public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.Basic

import Mathlib.CategoryTheory.Adjunction.Unique
import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
import TauCeti.CategoryTheory.GrothendieckGroup.Product.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Localization

/-!
# Multi-Term Semiorthogonal Decompositions, Functorial Triangles, and Verdier Quotients

Extends `PaperLib.CategoryTheory.Triangulated.Semiorthogonal` (`ObjectProperty.*`) with
`m`-term Postnikov semiorthogonal decompositions, functorial canonical-adjoint decomposition
triangles `C ⥤ Triangle C`, triangulated Verdier quotient equivalences `B ≌ C / A` and
`A ≌ C / B`, and concrete `D^b(FGModuleCat ℚ)` product-category witnesses.

## Main declarations

* `CategoryTheory.Triangulated.asEquivalenceFunctorCommShift`: shift-commutation transfer along
  `Functor.asEquivalence`.
* `CategoryTheory.Triangulated.IsMultiSemiorthogonal`, `isMultiSemiorthogonal_def`,
  `isMultiSemiorthogonal_iff`, `isMultiSemiorthogonal_two_iff`.
* `CategoryTheory.Triangulated.existsUnique_decomposition_δ`, `decompositionδ`,
  `decompositionTriangle`, `decompositionTriangle_distinguished`.
* `CategoryTheory.Triangulated.isEquivalence_right_comp_localization`, `rightVerdierEquiv`,
  `instIsTriangulatedRightVerdierEquiv`, `isEquivalence_left_comp_localization`,
  `leftVerdierEquiv`, `instIsTriangulatedLeftVerdierEquiv`.
* `CategoryTheory.Triangulated.nontrivial_triangulatedK0_boundedDerived_rat`,
  `not_isSemiorthogonalDecomposition_prodSndKernel_self`,
  `exists_nontrivial_admissible_semiorthogonalDecomposition`.
-/

@[expose] public section
namespace CategoryTheory
open Category Limits Preadditive Pretriangulated ZeroObject
universe w v u v₁ u₁ v₂ u₂

namespace Triangulated

section TriangulatedEquivHelper
variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  {D : Type u₂} [Category.{v₂} D] [HasShift D ℤ]

/-- Shift commutation on `F.asEquivalence.functor` transferred from `F`. -/
@[instance_reducible] noncomputable def asEquivalenceFunctorCommShift (F : C ⥤ D)
    [F.IsEquivalence] [F.CommShift ℤ] : F.asEquivalence.functor.CommShift ℤ := by
  rw [Functor.asEquivalence_functor]; infer_instance

end TriangulatedEquivHelper

section MultiSemiorthogonal
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `m`-term semiorthogonal decomposition `C = ⟨A₀, …, A_{m-1}⟩` via Postnikov filtrations
`0 = T m ⟶ … ⟶ T 0 = X` and triangles `T r.succ ⟶ T r.castSucc ⟶ Ar ⟶ T r.succ⟦1⟧`. -/
def IsMultiSemiorthogonal (m : ℕ) (A : Fin m → ObjectProperty C) : Prop :=
  (∀ r : Fin m, (A r).IsClosedUnderIsomorphisms ∧ (A r).IsTriangulated) ∧
    (∀ i j : Fin m, i < j → ∀ ⦃X Y : C⦄, A j X → A i Y → ∀ f : X ⟶ Y, f = 0) ∧
    ∀ X : C, ∃ T : Fin (m + 1) → C, T 0 = X ∧ IsZero (T (Fin.last m)) ∧
      ∀ r : Fin m, ∃ (Ar : C) (_ : A r Ar) (u : T r.succ ⟶ T r.castSucc)
        (v : T r.castSucc ⟶ Ar) (w : Ar ⟶ (T r.succ)⟦(1 : ℤ)⟧), Triangle.mk u v w ∈ distTriang C

/-- Definitional equality expanding `IsMultiSemiorthogonal m A`. -/
theorem isMultiSemiorthogonal_def (m : ℕ) (A : Fin m → ObjectProperty C) :
    IsMultiSemiorthogonal m A = ((∀ r : Fin m, (A r).IsClosedUnderIsomorphisms ∧
      (A r).IsTriangulated) ∧ (∀ i j : Fin m, i < j → ∀ ⦃X Y : C⦄, A j X → A i Y →
        ∀ f : X ⟶ Y, f = 0) ∧ ∀ X : C, ∃ T : Fin (m + 1) → C, T 0 = X ∧
          IsZero (T (Fin.last m)) ∧ ∀ r : Fin m, ∃ (Ar : C) (_ : A r Ar)
            (u : T r.succ ⟶ T r.castSucc) (v : T r.castSucc ⟶ Ar) (w : Ar ⟶ (T r.succ)⟦(1 : ℤ)⟧),
            Triangle.mk u v w ∈ distTriang C) := rfl

/-- Characterization of `IsMultiSemiorthogonal m A`. -/
@[grind =] theorem isMultiSemiorthogonal_iff (m : ℕ) (A : Fin m → ObjectProperty C) :
    IsMultiSemiorthogonal m A ↔ (∀ r : Fin m, (A r).IsClosedUnderIsomorphisms ∧
      (A r).IsTriangulated) ∧ (∀ i j : Fin m, i < j → ∀ ⦃X Y : C⦄, A j X → A i Y →
        ∀ f : X ⟶ Y, f = 0) ∧ ∀ X : C, ∃ T : Fin (m + 1) → C, T 0 = X ∧
          IsZero (T (Fin.last m)) ∧ ∀ r : Fin m, ∃ (Ar : C) (_ : A r Ar)
            (u : T r.succ ⟶ T r.castSucc) (v : T r.castSucc ⟶ Ar) (w : Ar ⟶ (T r.succ)⟦(1 : ℤ)⟧),
            Triangle.mk u v w ∈ distTriang C := Iff.rfl

/-- A `2`-term `IsMultiSemiorthogonal` on `![B, A]` is equivalent to isomorphism-closed
triangulated `B, A` forming `ObjectProperty.IsSemiorthogonalDecomposition B A`. -/
theorem isMultiSemiorthogonal_two_iff (B A : ObjectProperty C) :
    IsMultiSemiorthogonal 2 ![B, A] ↔
      B.IsClosedUnderIsomorphisms ∧ B.IsTriangulated ∧ A.IsClosedUnderIsomorphisms ∧
        A.IsTriangulated ∧ ObjectProperty.IsSemiorthogonalDecomposition B A := by
  rw [isMultiSemiorthogonal_iff, ObjectProperty.isSemiorthogonalDecomposition_iff]
  constructor
  · rintro ⟨hsub, horth, hfilt⟩
    have hB := hsub 0; have hA := hsub 1
    have : A.IsClosedUnderIsomorphisms := hA.1
    refine ⟨hB.1, hB.2, hA.1, hA.2, ⟨fun _ _ hAX hBY f ↦ horth 0 1 (by decide) hAX hBY f⟩,
      fun X ↦ ?_⟩
    obtain ⟨T, hT0, hT2, hstep⟩ := hfilt X
    obtain ⟨B0, hB0, u0, v0, w0, hΔ0⟩ := hstep 0
    obtain ⟨A1, hA1, u1, v1, w1, hΔ1⟩ := hstep 1
    have : IsIso v1 := (Triangle.isZero₁_iff_isIso₂ _ hΔ1).1 (hT2 : IsZero (T ((1 : Fin 2).succ)))
    exact ⟨T 1, B0, u0 ≫ eqToHom hT0, eqToHom hT0.symm ≫ v0, w0,
      A.prop_of_iso (asIso v1).symm hA1, hB0, isomorphic_distinguished _ hΔ0 _
        (Triangle.isoMk _ _ (Iso.refl _) (eqToIso hT0.symm) (Iso.refl _)
          (by simp) (by simp) (by simp))⟩
  · rintro ⟨hB_iso, hB_tri, hA_iso, hA_tri, hpair, hdec⟩
    refine ⟨fun r ↦ by fin_cases r; exacts [⟨hB_iso, hB_tri⟩, ⟨hA_iso, hA_tri⟩],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij; exact hpair.hom_eq_zero,
      fun X ↦ ?_⟩
    obtain ⟨AX, BX, u, v, w, hAX, hBX, hΔ⟩ := hdec X
    exact ⟨![X, AX, 0], rfl, isZero_zero C, fun r ↦ by
      fin_cases r; exacts [⟨BX, hBX, u, v, w, hΔ⟩, ⟨AX, hAX, 0, 𝟙 AX, 0,
        (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero C)).2
          (inferInstanceAs (IsIso (𝟙 AX)))⟩]⟩

end MultiSemiorthogonal

section AdjointInjectivityHelpers
variable {C : Type u} [Category.{v} C]

private lemma injective_comp_counit_app (A : ObjectProperty C) [A.ι.IsLeftAdjoint] (T : C)
    (X : A.FullSubcategory) :
    Function.Injective fun f : X.obj ⟶ A.ι.obj (A.ι.rightAdjoint.obj T) ↦
      f ≫ (Adjunction.ofIsLeftAdjoint A.ι).counit.app T :=
  fun f₁ f₂ hf ↦ congrArg A.ι.map <|
    ((Adjunction.ofIsLeftAdjoint A.ι).homEquiv X T).symm.injective <| by
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
      exact hf

private lemma injective_unit_app_comp (B : ObjectProperty C) [B.ι.IsRightAdjoint] (T : C)
    (Y : B.FullSubcategory) :
    Function.Injective fun f : B.ι.obj (B.ι.leftAdjoint.obj T) ⟶ Y.obj ↦
      (Adjunction.ofIsRightAdjoint B.ι).unit.app T ≫ f :=
  fun f₁ f₂ hf ↦ congrArg B.ι.map <|
    ((Adjunction.ofIsRightAdjoint B.ι).homEquiv T Y).injective <| by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      exact hf

end AdjointInjectivityHelpers

section FunctorialDecompositionAndQuotients
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Under `ObjectProperty.IsSemiorthogonalDecomposition B A`, every `T : C` admits a unique
connecting morphism `j(j^* T) ⟶ i(i^! T)⟦1⟧` completing `counit.app T` and `unit.app T` to a
distinguished triangle. -/
theorem existsUnique_decomposition_δ (B A : ObjectProperty C) [B.IsTriangulated]
    [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] (T : C) :
    have := ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition B A
    have := ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition B A
    ∃! w : B.ι.obj (B.ι.leftAdjoint.obj T) ⟶ (A.ι.obj (A.ι.rightAdjoint.obj T))⟦(1 : ℤ)⟧,
      Triangle.mk ((Adjunction.ofIsLeftAdjoint A.ι).counit.app T)
        ((Adjunction.ofIsRightAdjoint B.ι).unit.app T) w ∈ distTriang C := by
  have := ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition B A
  have := ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition B A
  let adjA := Adjunction.ofIsLeftAdjoint A.ι
  let adjB := Adjunction.ofIsRightAdjoint B.ι
  let eR := (ObjectProperty.sodRightAdjunction B A).rightAdjointUniq adjA
  let eL := (ObjectProperty.sodLeftAdjunction B A).leftAdjointUniq adjB
  let w₀ : B.ι.obj (B.ι.leftAdjoint.obj T) ⟶ (A.ι.obj (A.ι.rightAdjoint.obj T))⟦(1 : ℤ)⟧ :=
    B.ι.map (eL.inv.app T) ≫ ObjectProperty.sodConnMor B A T ≫ (A.ι.map (eR.hom.app T))⟦(1 : ℤ)⟧'
  have hΔ' : Triangle.mk (adjA.counit.app T) (adjB.unit.app T) w₀ ∈ distTriang C :=
    isomorphic_distinguished _ (ObjectProperty.sodTriangle_distinguished B A T) _ <| Iso.symm <|
      Triangle.isoMk _ _ (A.ι.mapIso (eR.app T)) (Iso.refl T) (B.ι.mapIso (eL.app T))
        (by
          have hc := Adjunction.rightAdjointUniq_hom_app_counit
            (ObjectProperty.sodRightAdjunction B A) adjA T
          simpa [eR] using hc.symm)
        (by
          have hu := Adjunction.unit_leftAdjointUniq_hom_app
            (ObjectProperty.sodLeftAdjunction B A) adjB T
          simpa [eL] using hu)
        (by
          have hL : B.ι.map (eL.hom.app T) ≫ B.ι.map (eL.inv.app T) = 𝟙 _ := by
            rw [← B.ι.map_comp, Iso.hom_inv_id_app, B.ι.map_id]
          change ObjectProperty.sodConnMor B A T ≫ (A.ι.map (eR.hom.app T))⟦(1 : ℤ)⟧' =
            B.ι.map (eL.hom.app T) ≫ B.ι.map (eL.inv.app T) ≫
              ObjectProperty.sodConnMor B A T ≫ (A.ι.map (eR.hom.app T))⟦(1 : ℤ)⟧'
          rw [← Category.assoc, hL, Category.id_comp]; rfl)
  refine ⟨w₀, hΔ', fun w₁ hw₁ ↦ ?_⟩
  let φ := ObjectProperty.sodTriangleMorphism B A hw₁ hΔ'
    (A.ι.rightAdjoint.obj T).property (B.ι.leftAdjoint.obj T).property (𝟙 T)
  have hφ₂ : φ.hom₂ = 𝟙 T := ObjectProperty.sodTriangleMorphism_hom₂ B A hw₁ hΔ' _ _ (𝟙 T)
  have hφ₁ : φ.hom₁ = 𝟙 _ := injective_comp_counit_app A T (A.ι.rightAdjoint.obj T) <| by
    simpa [hφ₂] using φ.comm₁.symm
  have hφ₃ : φ.hom₃ = 𝟙 _ := injective_unit_app_comp B T (B.ι.leftAdjoint.obj T) <| by
    simpa [hφ₂] using φ.comm₂
  simpa [hφ₁, hφ₃] using φ.comm₃

/-- Natural connecting transformation `j ∘ j^* ⟶ (i ∘ i^!)⟦1⟧` of `C = ⟨B, A⟩`. -/
noncomputable def decompositionδ (B A : ObjectProperty C) [B.IsTriangulated] [A.IsTriangulated]
    [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    have := ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition B A
    have := ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition B A
    B.ι.leftAdjoint ⋙ B.ι ⟶ (A.ι.rightAdjoint ⋙ A.ι) ⋙ shiftFunctor C (1 : ℤ) :=
  have := ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition B A
  have := ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition B A
  { app := fun T ↦ (existsUnique_decomposition_δ B A T).choose
    naturality := fun {T T'} f ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map]
      let adjA := Adjunction.ofIsLeftAdjoint A.ι
      let adjB := Adjunction.ofIsRightAdjoint B.ι
      let hT := (existsUnique_decomposition_δ B A T).choose_spec.1
      let hT' := (existsUnique_decomposition_δ B A T').choose_spec.1
      let φ := ObjectProperty.sodTriangleMorphism B A hT hT'
        (A.ι.rightAdjoint.obj T).property (B.ι.leftAdjoint.obj T').property f
      have hφ₂ : φ.hom₂ = f := ObjectProperty.sodTriangleMorphism_hom₂ B A hT hT' _ _ f
      have hφ₁ : φ.hom₁ = A.ι.map (A.ι.rightAdjoint.map f) :=
        injective_comp_counit_app A T' (A.ι.rightAdjoint.obj T) <| by
          have h1 := φ.comm₁.symm
          rw [hφ₂] at h1
          simpa using h1.trans (adjA.counit.naturality f).symm
      have hφ₃ : φ.hom₃ = B.ι.map (B.ι.leftAdjoint.map f) :=
        injective_unit_app_comp B T (B.ι.leftAdjoint.obj T') <| by
          have h2 := φ.comm₂
          rw [hφ₂] at h2
          simpa using h2.trans (adjB.unit.naturality f)
      simpa [hφ₁, hφ₃] using φ.comm₃.symm }

/-- Functorial decomposition triangle `T ↦ (i(i^! T) ⟶ T ⟶ j(j^* T) ⟶ i(i^! T)⟦1⟧)`. -/
noncomputable def decompositionTriangle (B A : ObjectProperty C) [B.IsTriangulated]
    [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] : C ⥤ Triangle C :=
  have := ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition B A
  have := ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition B A
  Triangle.functorMk (Adjunction.ofIsLeftAdjoint A.ι).counit
    (Adjunction.ofIsRightAdjoint B.ι).unit (decompositionδ B A)

/-- Definitional equality expanding `decompositionTriangle B A`. -/
theorem decompositionTriangle_def (B A : ObjectProperty C) [B.IsTriangulated] [A.IsTriangulated]
    [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    decompositionTriangle B A =
      (have := ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition B A
       have := ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition B A
       Triangle.functorMk (Adjunction.ofIsLeftAdjoint A.ι).counit
         (Adjunction.ofIsRightAdjoint B.ι).unit (decompositionδ B A)) := rfl

/-- The first morphism of `(decompositionTriangle B A).obj T` is the counit of `A.ι`. -/
@[simp, grind =] theorem decompositionTriangle_obj_mor₁ (B A : ObjectProperty C)
    [B.IsTriangulated] [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A]
    (T : C) :
    ((decompositionTriangle B A).obj T).mor₁ =
      (have := ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition B A
       (Adjunction.ofIsLeftAdjoint A.ι).counit.app T) := rfl

/-- The second morphism of `(decompositionTriangle B A).obj T` is the unit of `B.ι`. -/
@[simp, grind =] theorem decompositionTriangle_obj_mor₂ (B A : ObjectProperty C)
    [B.IsTriangulated] [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A]
    (T : C) :
    ((decompositionTriangle B A).obj T).mor₂ =
      (have := ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition B A
       (Adjunction.ofIsRightAdjoint B.ι).unit.app T) := rfl

/-- The third morphism of `(decompositionTriangle B A).obj T` is `(decompositionδ B A).app T`. -/
@[simp, grind =] theorem decompositionTriangle_obj_mor₃ (B A : ObjectProperty C)
    [B.IsTriangulated] [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A]
    (T : C) :
    ((decompositionTriangle B A).obj T).mor₃ = (decompositionδ B A).app T := rfl

/-- Every value `(decompositionTriangle B A).obj T` is a distinguished triangle in `C`. -/
theorem decompositionTriangle_distinguished (B A : ObjectProperty C) [B.IsTriangulated]
    [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] (T : C) :
    (decompositionTriangle B A).obj T ∈ distTriang C :=
  (existsUnique_decomposition_δ B A T).choose_spec.1

/-- Under `C = ⟨B, A⟩`, `B.ι ⋙ L` is an equivalence for any localization `L` at `A.trW`. -/
theorem isEquivalence_right_comp_localization [IsTriangulated C] (B A : ObjectProperty C)
    [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A]
    {D : Type u₁} [Category.{v₁} D] (L : C ⥤ D) [L.IsLocalization A.trW] :
    (B.ι ⋙ L).IsEquivalence :=
  ObjectProperty.isEquivalence_ι_comp_of_le_rightOrthogonal L
    (ObjectProperty.le_rightOrthogonal_of_isSemiorthogonalPair B A) fun T ↦
      ⟨ObjectProperty.sodLeftObj B A T, ObjectProperty.sodUnitMor B A T,
        ObjectProperty.sodLeftObj_prop B A T,
        ObjectProperty.trW.mk' A (ObjectProperty.sodTriangle_distinguished B A T)
          (ObjectProperty.sodRightObj_prop B A T)⟩

/-- Under `C = ⟨B, A⟩`, `A.ι ⋙ L` is an equivalence for any localization `L` at `B.trW`. -/
theorem isEquivalence_left_comp_localization [IsTriangulated C] (B A : ObjectProperty C)
    [B.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A]
    {D : Type u₁} [Category.{v₁} D] (L : C ⥤ D) [L.IsLocalization B.trW] :
    (A.ι ⋙ L).IsEquivalence :=
  ObjectProperty.isEquivalence_ι_comp_of_le_leftOrthogonal L
    (ObjectProperty.le_leftOrthogonal_of_isSemiorthogonalPair B A) fun T ↦
      ⟨ObjectProperty.sodRightObj B A T, ObjectProperty.sodCounitMor B A T,
        ObjectProperty.sodRightObj_prop B A T,
        ObjectProperty.trW.mk B (ObjectProperty.sodTriangle_distinguished B A T)
          (ObjectProperty.sodLeftObj_prop B A T)⟩

/-- Equivalence `B.FullSubcategory ≌ A.trW.Localization` (`B ≌ C / A`) induced by `C = ⟨B, A⟩`. -/
noncomputable def rightVerdierEquiv [IsTriangulated C] (B A : ObjectProperty C)
    [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    B.FullSubcategory ≌ A.trW.Localization :=
  have := isEquivalence_right_comp_localization B A A.trW.Q
  (B.ι ⋙ A.trW.Q).asEquivalence

/-- The forward functor of `rightVerdierEquiv B A` is `B.ι ⋙ A.trW.Q`. -/
@[simp, grind =] theorem rightVerdierEquiv_functor [IsTriangulated C] (B A : ObjectProperty C)
    [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (rightVerdierEquiv B A).functor = B.ι ⋙ A.trW.Q := rfl

/-- Shift commutation on `(rightVerdierEquiv B A).functor`. -/
@[instance_reducible] noncomputable instance instCommShiftRightVerdierEquivFunctor
    [IsTriangulated C] (B A : ObjectProperty C) [B.IsTriangulated] [A.IsTriangulated]
    [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (rightVerdierEquiv B A).functor.CommShift ℤ :=
  have := isEquivalence_right_comp_localization B A A.trW.Q
  asEquivalenceFunctorCommShift (B.ι ⋙ A.trW.Q)

/-- Shift commutation on `(rightVerdierEquiv B A).inverse`. -/
@[instance_reducible] noncomputable instance instCommShiftRightVerdierEquivInverse
    [IsTriangulated C] (B A : ObjectProperty C) [B.IsTriangulated] [A.IsTriangulated]
    [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (rightVerdierEquiv B A).inverse.CommShift ℤ :=
  (rightVerdierEquiv B A).commShiftInverse ℤ

/-- Shift compatibility of `rightVerdierEquiv B A`. -/
instance instCommShiftRightVerdierEquiv [IsTriangulated C] (B A : ObjectProperty C)
    [B.IsTriangulated] [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (rightVerdierEquiv B A).CommShift ℤ :=
  (rightVerdierEquiv B A).commShift_of_functor ℤ

/-- The Verdier quotient equivalence `B ≌ C / A` is triangulated. -/
instance instIsTriangulatedRightVerdierEquiv [IsTriangulated C] (B A : ObjectProperty C)
    [B.IsTriangulated] [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (rightVerdierEquiv B A).IsTriangulated :=
  Equivalence.IsTriangulated.mk' (rightVerdierEquiv B A)
    (Functor.isTriangulated_of_iso (Iso.refl (B.ι ⋙ A.trW.Q)))

/-- Equivalence `A.FullSubcategory ≌ B.trW.Localization` (`A ≌ C / B`) induced by `C = ⟨B, A⟩`. -/
noncomputable def leftVerdierEquiv [IsTriangulated C] (B A : ObjectProperty C)
    [B.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    A.FullSubcategory ≌ B.trW.Localization :=
  have := isEquivalence_left_comp_localization B A B.trW.Q
  (A.ι ⋙ B.trW.Q).asEquivalence

/-- The forward functor of `leftVerdierEquiv B A` is `A.ι ⋙ B.trW.Q`. -/
@[simp, grind =] theorem leftVerdierEquiv_functor [IsTriangulated C] (B A : ObjectProperty C)
    [B.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (leftVerdierEquiv B A).functor = A.ι ⋙ B.trW.Q := rfl

/-- Shift commutation on `(leftVerdierEquiv B A).functor`. -/
@[instance_reducible] noncomputable instance instCommShiftLeftVerdierEquivFunctor
    [IsTriangulated C] (B A : ObjectProperty C) [B.IsTriangulated] [A.IsTriangulated]
    [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (leftVerdierEquiv B A).functor.CommShift ℤ :=
  have := isEquivalence_left_comp_localization B A B.trW.Q
  asEquivalenceFunctorCommShift (A.ι ⋙ B.trW.Q)

/-- Shift commutation on `(leftVerdierEquiv B A).inverse`. -/
@[instance_reducible] noncomputable instance instCommShiftLeftVerdierEquivInverse
    [IsTriangulated C] (B A : ObjectProperty C) [B.IsTriangulated] [A.IsTriangulated]
    [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (leftVerdierEquiv B A).inverse.CommShift ℤ :=
  (leftVerdierEquiv B A).commShiftInverse ℤ

/-- Shift compatibility of `leftVerdierEquiv B A`. -/
instance instCommShiftLeftVerdierEquiv [IsTriangulated C] (B A : ObjectProperty C)
    [B.IsTriangulated] [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (leftVerdierEquiv B A).CommShift ℤ :=
  (leftVerdierEquiv B A).commShift_of_functor ℤ

/-- The Verdier quotient equivalence `A ≌ C / B` is triangulated. -/
instance instIsTriangulatedLeftVerdierEquiv [IsTriangulated C] (B A : ObjectProperty C)
    [B.IsTriangulated] [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] :
    (leftVerdierEquiv B A).IsTriangulated :=
  Equivalence.IsTriangulated.mk' (leftVerdierEquiv B A)
    (Functor.isTriangulated_of_iso (Iso.refl (A.ι ⋙ B.trW.Q)))

end FunctorialDecompositionAndQuotients

section ConcreteBoundedDerivedWitness

/-- Standard derived category structure on `FGModuleCat.{0} ℚ`. -/
noncomputable local instance instHasDerivedCategoryFGModuleCatRatSemiorthogonal :
    HasDerivedCategory (FGModuleCat.{0} ℚ) := HasDerivedCategory.standard (FGModuleCat.{0} ℚ)

/-- Essentially small instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRatSemiorthogonal :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))

/-- Essentially small instance on `D^b(FGModuleCat.{0} ℚ) × D^b(FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallProdBoundedDerivedRatSemiorthogonal : EssentiallySmall.{1}
    (DerivedCategory.Bounded (FGModuleCat.{0} ℚ) × DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{1} _

/-- The triangulated Grothendieck group of `D^b(FGModuleCat ℚ)` is nontrivial (`≃+ ℤ`). -/
theorem nontrivial_triangulatedK0_boundedDerived_rat :
    Nontrivial (TauCeti.TriangulatedK0 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))) :=
  ((TauCeti.AbelianK0.finrankEquiv ℚ).symm.trans
    (TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ))).injective.nontrivial

/-- Negative witness: `(D × {0}, D × {0})` fails semiorthogonality in `D × D` (`D = D^b(ℚ)`). -/
theorem not_isSemiorthogonalDecomposition_prodSndKernel_self :
    ¬ ObjectProperty.IsSemiorthogonalDecomposition
      (Prod.snd (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))
        (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))).kernel
      (Prod.snd (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))
        (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))).kernel := by
  intro h; let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
  let Q0 : D := (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj
    (FGModuleCat.of ℚ ℚ)
  have hmem : (Prod.snd D D).kernel (Q0, (0 : D)) := isZero_zero D
  have hclass0 : (TauCeti.TriangulatedK0.of Q0 : TauCeti.TriangulatedK0 D) = 0 :=
    TauCeti.TriangulatedK0.of_eq_zero_of_isZero <| (IsZero.iff_id_eq_zero Q0).2 <|
      congrArg (Prod.fst D D).map (h.hom_eq_zero hmem hmem (𝟙 (Q0, (0 : D))))
  have hsymm : (TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ)).symm
      (TauCeti.TriangulatedK0.of Q0) = TauCeti.AbelianK0.of (FGModuleCat.of ℚ ℚ) :=
    (TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ)).injective (by simp [Q0])
  have hfin : TauCeti.AbelianK0.finrank ℚ ((TauCeti.AbelianK0.boundedDerivedK0Equiv
      (FGModuleCat.{0} ℚ)).symm (TauCeti.TriangulatedK0.of Q0)) = 1 := by
    rw [hsymm, TauCeti.AbelianK0.finrank_of]; exact_mod_cast Module.finrank_self ℚ
  rw [hclass0, map_zero, map_zero] at hfin; omega

/-- Positive and negative `[Nontrivial]` witness on `D × D` (`D = D^b(FGModuleCat ℚ)`): two-sided
admissible `B, A` forming `D × D = ⟨B, A⟩` with nontrivial `K₀` on `B, A, D × D` and
`¬ (D × D = ⟨A, A⟩)`. -/
theorem exists_nontrivial_admissible_semiorthogonalDecomposition :
    ∃ (B A : ObjectProperty (DerivedCategory.Bounded (FGModuleCat.{0} ℚ) ×
        DerivedCategory.Bounded (FGModuleCat.{0} ℚ)))
      (_ : B.IsTriangulated) (_ : A.IsTriangulated),
      B.IsTwoSidedAdmissible ∧ A.IsTwoSidedAdmissible ∧
        ObjectProperty.IsSemiorthogonalDecomposition B A ∧
        ¬ ObjectProperty.IsSemiorthogonalDecomposition A A ∧
        Nontrivial (TauCeti.TriangulatedK0 B.FullSubcategory) ∧
        Nontrivial (TauCeti.TriangulatedK0 A.FullSubcategory) ∧
        Nontrivial (TauCeti.TriangulatedK0 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ) ×
          DerivedCategory.Bounded (FGModuleCat.{0} ℚ))) := by
  let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
  have : Nontrivial (TauCeti.TriangulatedK0 D) := nontrivial_triangulatedK0_boundedDerived_rat
  have hB_nt : Nontrivial (TauCeti.TriangulatedK0 (Prod.fst D D).kernel.FullSubcategory) :=
    (TauCeti.TriangulatedK0.surjective_of_forall_of_mem_range
      (f := TauCeti.TriangulatedK0.map ((Prod.fst D D).kernel.ι ⋙ Prod.snd D D)) fun X ↦
        ⟨TauCeti.TriangulatedK0.of ⟨(0, X), isZero_zero D⟩, by simp⟩).nontrivial
  have hA_nt : Nontrivial (TauCeti.TriangulatedK0 (Prod.snd D D).kernel.FullSubcategory) :=
    (TauCeti.TriangulatedK0.surjective_of_forall_of_mem_range
      (f := TauCeti.TriangulatedK0.map ((Prod.snd D D).kernel.ι ⋙ Prod.fst D D)) fun X ↦
        ⟨TauCeti.TriangulatedK0.of ⟨(X, 0), isZero_zero D⟩, by simp⟩).nontrivial
  exact ⟨(Prod.fst D D).kernel, (Prod.snd D D).kernel, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    not_isSemiorthogonalDecomposition_prodSndKernel_self, hB_nt, hA_nt,
    (TauCeti.TriangulatedK0.prodEquiv (C := D) (D := D)).symm.injective.nontrivial⟩

end ConcreteBoundedDerivedWitness

end Triangulated
end CategoryTheory
