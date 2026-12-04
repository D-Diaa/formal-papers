module

public import PaperLib.RepresentationTheory.GeometricSatake.PerverseTilting.Equivalence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Derived-Category Realizations of the Parity--Tilting Equivalence

This module provides unconditional derived-category realizations of the perverse parity--tilting
equivalence over projective--injective objects and over fields:

1. **Derived-category realizations over projective--injective objects**:
   Unconditional verification on `DerivedCategory B` for any non-zero projective-injective object
   `S : B` (`CategoryTheory.derivedCategoryPerverseParityTiltingEquivalence`,
   `CategoryTheory.derivedCategory_projInj_realization`), separating the degree-`0` perverse
   parity--tilting object `S[0]` from its non-heart odd shift `S[0]⟦1⟧`.
2. **Concrete field specialization**:
   Specialization to `B = ModuleCat.{u} K` and `S = ModuleCat.of K K` over any field `K` via
   Baer's criterion (`CategoryTheory.moduleCat_self_projective_and_injective`,
   `CategoryTheory.moduleCatFieldPerverseParityTiltingEquivalence`,
   `CategoryTheory.moduleCat_field_derived_realization`).

## Main declarations

- `CategoryTheory.derivedCategory_heart_isEvenComplex_zero`,
  `CategoryTheory.derivedCategory_hom_to_single_zero_shift_one_eq_zero`,
  `CategoryTheory.derivedCategory_hom_from_single_zero_to_shift_one_eq_zero`,
  `CategoryTheory.derivedCategoryPerverseParityTiltingEquivalence`,
  `CategoryTheory.derivedCategory_projInj_realization`,
  `CategoryTheory.moduleCat_self_projective_and_injective`,
  `CategoryTheory.moduleCatFieldPerverseParityTiltingEquivalence`,
  `CategoryTheory.moduleCat_field_derived_realization`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits ZeroObject Pretriangulated

/-! ### Concrete derived-category realizations over projective--injective objects and fields -/

section DerivedCategoryRealization

variable {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B]

private lemma isCohomologyParity_zero_of_derived_heart {F : DerivedCategory B}
    (hF : (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory B)).heart F) :
    IsCohomologyParity (DerivedCategory.homologyFunctor B 0) 0 F := by
  rw [Triangulated.TStructure.mem_heart_iff] at hF
  obtain ⟨hLE, hGE⟩ := hF
  rw [isCohomologyParity_iff]
  intro n hn
  have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ Int.cast_zero)
  have hShiftZero : Limits.IsZero ((DerivedCategory.homologyFunctor B n).obj F) := by
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · exact DerivedCategory.isZero_of_isGE F 0 n hlt
    · exact absurd rfl hn0
    · exact DerivedCategory.isZero_of_isLE F 0 n hgt
  exact hShiftZero.of_iso (((DerivedCategory.homologyFunctor B 0).isoShift n).app F)

/-- In the canonical `t`-structure on `DerivedCategory B`, every heart object has vanishing nonzero
cohomology and is therefore `0`-even on the single-stratum identity setup. -/
theorem derivedCategory_heart_isEvenComplex_zero {F : DerivedCategory B}
    (hF : (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory B)).heart F) :
    IsEvenComplex (DerivedCategory.homologyFunctor B 0)
      (fun (_ : Unit) ↦ 𝟭 (DerivedCategory B)) (fun (_ : Unit) ↦ 𝟭 (DerivedCategory B))
      (fun _ ↦ 0) F := by
  rw [isEvenComplex_iff, isStarParity_iff, isShriekParity_iff]
  exact ⟨fun _ ↦ isCohomologyParity_zero_of_derived_heart hF,
    fun _ ↦ isCohomologyParity_zero_of_derived_heart hF⟩

/-- For any injective object `S : B` and any `F : DerivedCategory B` with `F.IsGE 0`, every
morphism `F ⟶ (DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S))⟦1⟧` vanishes. -/
theorem derivedCategory_hom_to_single_zero_shift_one_eq_zero (S : B) [Injective S]
    {F : DerivedCategory B} [F.IsGE 0]
    (h : F ⟶ (DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S))⟦(1 : ℤ)⟧) :
    h = 0 := by
  obtain ⟨K, _, ⟨eF⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE F 0
  let eS :
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S))⟦(1 : ℤ)⟧ ≅
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor B (-1)).obj S) :=
    ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by omega)).app S
  have hφ : eF.inv ≫ h ≫ eS.hom = 0 :=
    DerivedCategory.to_singleFunctor_obj_eq_zero_of_injective
      (eF.inv ≫ h ≫ eS.hom) 0 (by omega)
  rw [← cancel_epi eF.inv, ← cancel_mono eS.hom, Limits.comp_zero, Limits.zero_comp,
    Category.assoc]
  exact hφ

/-- For any projective object `S : B` and any `F : DerivedCategory B` with `F.IsLE 0`, every
morphism `DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S) ⟶ F⟦1⟧` vanishes. -/
theorem derivedCategory_hom_from_single_zero_to_shift_one_eq_zero (S : B) [Projective S]
    {F : DerivedCategory B} [F.IsLE 0]
    (h : DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S) ⟶ F⟦(1 : ℤ)⟧) :
    h = 0 := by
  have : (F⟦(1 : ℤ)⟧).IsLE (-1) :=
    DerivedCategory.TStructure.t.isLE_shift F 0 1 (-1) (by omega)
  obtain ⟨L, _, ⟨eL⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE (F⟦(1 : ℤ)⟧) (-1)
  have hφ : h ≫ eL.hom = 0 :=
    DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective (h ≫ eL.hom) (-1) (by omega)
  rw [← cancel_mono eL.hom, Limits.zero_comp]
  exact hφ

/-- Explicit full-subcategory equivalence between normalized perverse parity sheaves and perverse
Ringel tilting objects on `DerivedCategory B` relative to a projective-injective object `S : B` in
degree `0`. -/
noncomputable def derivedCategoryPerverseParityTiltingEquivalence (S : B) [Projective S]
    [Injective S] :
    (normalizedPerverseParity
      (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory B))
      (DerivedCategory.homologyFunctor B 0)
      (fun (_ : Unit) ↦ 𝟭 (DerivedCategory B)) (fun (_ : Unit) ↦ 𝟭 (DerivedCategory B))
      (fun _ ↦ 0)).FullSubcategory ≌
      (perverseRingelTilting
        (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory B))
        (fun (_ : Unit) ↦ DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S))
        (fun (_ : Unit) ↦
          DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S))).FullSubcategory :=
  have : DerivedCategory.TStructure.t.IsGE (0 : DerivedCategory B) 2 :=
    (DerivedCategory.isGE_iff (0 : DerivedCategory B) 2).mpr fun i _ ↦
      (DerivedCategory.homologyFunctor B i).map_isZero (Limits.isZero_zero _)
  have : DerivedCategory.TStructure.t.IsLE (0 : DerivedCategory B) (-2) :=
    (DerivedCategory.isLE_iff (0 : DerivedCategory B) (-2)).mpr fun i _ ↦
      (DerivedCategory.homologyFunctor B i).map_isZero (Limits.isZero_zero _)
  perverseParityTiltingEquivalence
    DerivedCategory.TStructure.t
    (DerivedCategory.homologyFunctor B 0)
    (fun (_ : Unit) ↦ 𝟭 (DerivedCategory B)) (fun (_ : Unit) ↦ 𝟭 (DerivedCategory B))
    (fun _ ↦ 0)
    (tailA := fun _ ↦ 0) (tailB := fun _ ↦ 0)
    (ι := fun _ ↦ 𝟙 _) (π := fun _ ↦ 0) (δ := fun _ ↦ 0)
    (j := fun _ ↦ 0) (p := fun _ ↦ 𝟙 _) (η := fun _ ↦ 0)
    (fun _ ↦ Pretriangulated.contractible_distinguished _)
    (fun _ ↦ Pretriangulated.contractible_distinguished₁ _)
    (fun F hHeart _ _ h ↦ by
      have : F.IsGE 0 := ((DerivedCategory.TStructure.t.mem_heart_iff F).mp hHeart).2
      exact derivedCategory_hom_to_single_zero_shift_one_eq_zero S h)
    (fun F hHeart _ _ h ↦ by
      have : F.IsLE 0 := ((DerivedCategory.TStructure.t.mem_heart_iff F).mp hHeart).1
      exact derivedCategory_hom_from_single_zero_to_shift_one_eq_zero S h)
    (fun _ hHeart _ ↦
      ((isEvenComplex_iff _ _ _ _ _).mp (derivedCategory_heart_isEvenComplex_zero hHeart)).1)
    (fun _ hHeart _ ↦
      ((isEvenComplex_iff _ _ _ _ _).mp (derivedCategory_heart_isEvenComplex_zero hHeart)).2)

/-- **Derived-category realization over projective--injective generators**: for any non-zero object
`S : B` that is both projective and injective in `B`, the single-stratum setup on
`DerivedCategory B` with `S₀ = DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S)`
satisfies all hypotheses of the even-tail parity--tilting equivalence, `S₀` is a non-zero
normalized perverse parity and perverse Ringel tilting object, and `S₀⟦1⟧` is a non-zero odd
complex outside the heart belonging to neither `normalizedPerverseParity` nor
`perverseRingelTilting`. -/
theorem derivedCategory_projInj_realization {S : B} (hS : ¬ Limits.IsZero S)
    [Projective S] [Injective S] :
    let t : Triangulated.TStructure (DerivedCategory B) := DerivedCategory.TStructure.t
    let H0 : DerivedCategory B ⥤ B := DerivedCategory.homologyFunctor B 0
    let res : Unit → DerivedCategory B ⥤ DerivedCategory B := fun _ ↦ 𝟭 (DerivedCategory B)
    let dagger : Unit → ZMod 2 := fun _ ↦ 0
    let S₀ : DerivedCategory B := DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj S)
    let fam : Unit → DerivedCategory B := fun _ ↦ S₀
    (Triangle.mk (𝟙 S₀) (0 : S₀ ⟶ 0) (0 : (0 : DerivedCategory B) ⟶ S₀⟦(1 : ℤ)⟧) ∈
        distTriang (DerivedCategory B) ∧
      Triangle.mk (0 : (0 : DerivedCategory B) ⟶ S₀) (𝟙 S₀)
        (0 : S₀ ⟶ (0 : DerivedCategory B)⟦(1 : ℤ)⟧) ∈ distTriang (DerivedCategory B)) ∧
    (t.IsGE (0 : DerivedCategory B) 2 ∧ t.IsLE (0 : DerivedCategory B) (-2)) ∧
    ((∀ ⦃F : DerivedCategory B⦄, t.heart F → IsStarParity H0 res dagger F →
        ∀ (_ : Unit) (h : F ⟶ S₀⟦(1 : ℤ)⟧), h = 0) ∧
      (∀ ⦃F : DerivedCategory B⦄, t.heart F → IsShriekParity H0 res dagger F →
        ∀ (_ : Unit) (h : S₀ ⟶ F⟦(1 : ℤ)⟧), h = 0) ∧
      (∀ ⦃F : DerivedCategory B⦄, t.heart F →
        (∀ (_ : Unit) (h : F ⟶ S₀⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 res dagger F) ∧
      (∀ ⦃F : DerivedCategory B⦄, t.heart F →
        (∀ (_ : Unit) (h : S₀ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 res dagger F)) ∧
    normalizedPerverseParity t H0 res res dagger = perverseRingelTilting t fam fam ∧
    (¬ Limits.IsZero S₀ ∧
      normalizedPerverseParity t H0 res res dagger S₀ ∧
      perverseRingelTilting t fam fam S₀) ∧
    (¬ Limits.IsZero (S₀⟦(1 : ℤ)⟧) ∧
      IsOddComplex H0 res res dagger (S₀⟦(1 : ℤ)⟧) ∧
      ¬ t.heart (S₀⟦(1 : ℤ)⟧) ∧
      ¬ normalizedPerverseParity t H0 res res dagger (S₀⟦(1 : ℤ)⟧) ∧
      ¬ perverseRingelTilting t fam fam (S₀⟦(1 : ℤ)⟧)) := by
  intro t H0 res dagger S₀ fam
  have hStarOrth : ∀ ⦃F : DerivedCategory B⦄, t.heart F → IsStarParity H0 res dagger F →
      ∀ (_ : Unit) (h : F ⟶ S₀⟦(1 : ℤ)⟧), h = 0 := fun F hHeart _ _ h ↦ by
    have : F.IsGE 0 := ((t.mem_heart_iff F).mp hHeart).2
    exact derivedCategory_hom_to_single_zero_shift_one_eq_zero S h
  have hShriekOrth : ∀ ⦃F : DerivedCategory B⦄, t.heart F → IsShriekParity H0 res dagger F →
      ∀ (_ : Unit) (h : S₀ ⟶ F⟦(1 : ℤ)⟧), h = 0 := fun F hHeart _ _ h ↦ by
    have : F.IsLE 0 := ((t.mem_heart_iff F).mp hHeart).1
    exact derivedCategory_hom_from_single_zero_to_shift_one_eq_zero S h
  have hStarDetect : ∀ ⦃F : DerivedCategory B⦄, t.heart F →
      (∀ (_ : Unit) (h : F ⟶ S₀⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 res dagger F :=
    fun _ hHeart _ ↦
      ((isEvenComplex_iff H0 res res dagger _).mp
        (derivedCategory_heart_isEvenComplex_zero hHeart)).1
  have hShriekDetect : ∀ ⦃F : DerivedCategory B⦄, t.heart F →
      (∀ (_ : Unit) (h : S₀ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 res dagger F :=
    fun _ hHeart _ ↦
      ((isEvenComplex_iff H0 res res dagger _).mp
        (derivedCategory_heart_isEvenComplex_zero hHeart)).2
  have : t.IsGE (0 : DerivedCategory B) 2 :=
    (DerivedCategory.isGE_iff (0 : DerivedCategory B) 2).mpr fun i _ ↦
      (DerivedCategory.homologyFunctor B i).map_isZero (Limits.isZero_zero _)
  have : t.IsLE (0 : DerivedCategory B) (-2) :=
    (DerivedCategory.isLE_iff (0 : DerivedCategory B) (-2)).mpr fun i _ ↦
      (DerivedCategory.homologyFunctor B i).map_isZero (Limits.isZero_zero _)
  have hEq : normalizedPerverseParity t H0 res res dagger = perverseRingelTilting t fam fam :=
    normalizedPerverseParity_eq_perverseRingelTilting t H0 res res dagger
      (tailA := fun _ ↦ 0) (tailB := fun _ ↦ 0)
      (ι := fun _ ↦ 𝟙 S₀) (π := fun _ ↦ 0) (δ := fun _ ↦ 0)
      (j := fun _ ↦ 0) (p := fun _ ↦ 𝟙 S₀) (η := fun _ ↦ 0)
      (fun _ ↦ Pretriangulated.contractible_distinguished S₀)
      (fun _ ↦ Pretriangulated.contractible_distinguished₁ S₀)
      hStarOrth hShriekOrth hStarDetect hShriekDetect
  let eH0 : H0.obj S₀ ≅ S :=
    (DerivedCategory.homologyFunctorFactors B 0).app ((CochainComplex.singleFunctor B 0).obj S) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 S
  have hNotZeroS₀ : ¬ Limits.IsZero S₀ := fun hZ ↦
    hS ((H0.map_isZero hZ).of_iso eH0.symm)
  have hHeartS₀ : t.heart S₀ := by
    change t.heart ((DerivedCategory.singleFunctor B 0).obj S)
    exact (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩
  have hEvenS₀ : IsEvenComplex H0 res res dagger S₀ :=
    derivedCategory_heart_isEvenComplex_zero hHeartS₀
  have hNormS₀ : normalizedPerverseParity t H0 res res dagger S₀ := ⟨hHeartS₀, hEvenS₀⟩
  have hTiltS₀ : perverseRingelTilting t fam fam S₀ := hEq ▸ hNormS₀
  have hNotZeroS₁ : ¬ Limits.IsZero (S₀⟦(1 : ℤ)⟧) := fun hZ ↦
    hNotZeroS₀
      (((shiftFunctor (DerivedCategory B) (-1 : ℤ)).map_isZero hZ).of_iso
        ((shiftEquiv (DerivedCategory B) (1 : ℤ)).unitIso.app S₀))
  have hOddS₁ : IsOddComplex H0 res res dagger (S₀⟦(1 : ℤ)⟧) := hEvenS₀.shift_one
  have hNotHeartS₁ : ¬ t.heart (S₀⟦(1 : ℤ)⟧) := by
    intro hHeart1
    have : t.IsGE (S₀⟦(1 : ℤ)⟧) 0 := ((t.mem_heart_iff _).mp hHeart1).2
    have : t.IsGE S₀ 1 := t.isGE_of_shift S₀ 1 1 0 (by omega)
    have : t.IsLE S₀ 0 := ((t.mem_heart_iff S₀).mp hHeartS₀).1
    exact hNotZeroS₀ (t.isZero S₀ 0 1 (by omega))
  exact ⟨⟨Pretriangulated.contractible_distinguished S₀,
      Pretriangulated.contractible_distinguished₁ S₀⟩,
    ⟨inferInstance, inferInstance⟩,
    ⟨hStarOrth, hShriekOrth, hStarDetect, hShriekDetect⟩,
    hEq,
    ⟨hNotZeroS₀, hNormS₀, hTiltS₀⟩,
    ⟨hNotZeroS₁, hOddS₁, hNotHeartS₁,
      fun h ↦ hNotHeartS₁ ((prop_normalizedPerverseParity_iff t H0 res res dagger _).mp h).1,
      fun h ↦ hNotHeartS₁ ((prop_perverseRingelTilting_iff t fam fam _).mp h).1⟩⟩

end DerivedCategoryRealization

section FieldSpecialization

private lemma moduleBaer_self_of_field (K : Type u) [Field K] : Module.Baer K K := by
  intro I g
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · refine ⟨0, fun x hx ↦ ?_⟩
    simp only [Submodule.mem_bot] at hx
    have hSub : (⟨x, hx⟩ : (⊥ : Ideal K)) = 0 := Subtype.ext hx
    rw [hSub, map_zero, LinearMap.zero_apply]
  · refine ⟨LinearMap.id.smulRight (g ⟨1, Submodule.mem_top⟩), fun x hx ↦ ?_⟩
    have hSub : (⟨x, hx⟩ : (⊤ : Ideal K)) = x • (⟨1, Submodule.mem_top⟩ : (⊤ : Ideal K)) :=
      Subtype.ext (by simp)
    rw [hSub, map_smul, LinearMap.smulRight_apply, LinearMap.id_apply]

/-- Over any field `K`, the rank-`1` module `ModuleCat.of K K` is both projective (via its
singleton `K`-basis) and injective (via `Module.Baer.injective` and `Ideal.eq_bot_or_top`) in
`ModuleCat.{u} K`. -/
theorem moduleCat_self_projective_and_injective (K : Type u) [Field K] :
    Projective (ModuleCat.of K K) ∧ Injective (ModuleCat.of K K) := by
  have : Module.Injective K K := (moduleBaer_self_of_field K).injective
  exact ⟨ModuleCat.projective_of_free (Module.Basis.singleton Unit K),
    Module.injective_object_of_injective_module K K⟩

private lemma not_isZero_moduleCat_self_of_field (K : Type u) [Field K] :
    ¬ Limits.IsZero (ModuleCat.of K K) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact not_subsingleton (ModuleCat.of K K)

/-- Over any field `K`, the rank-`1` free module `ModuleCat.of K K` is both projective and injective
in `ModuleCat.{u} K`, inducing the canonical full-subcategory equivalence between normalized
perverse parity sheaves and perverse Ringel tilting objects in
`DerivedCategory (ModuleCat.{u} K)`. -/
noncomputable def moduleCatFieldPerverseParityTiltingEquivalence (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] :
    (normalizedPerverseParity
      (DerivedCategory.TStructure.t :
        Triangulated.TStructure (DerivedCategory (ModuleCat.{u} K)))
      (DerivedCategory.homologyFunctor (ModuleCat.{u} K) 0)
      (fun (_ : Unit) ↦ 𝟭 (DerivedCategory (ModuleCat.{u} K)))
      (fun (_ : Unit) ↦ 𝟭 (DerivedCategory (ModuleCat.{u} K)))
      (fun _ ↦ 0)).FullSubcategory ≌
      (perverseRingelTilting
        (DerivedCategory.TStructure.t :
          Triangulated.TStructure (DerivedCategory (ModuleCat.{u} K)))
        (fun (_ : Unit) ↦
          DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} K) 0).obj
            (ModuleCat.of K K)))
        (fun (_ : Unit) ↦
          DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} K) 0).obj
            (ModuleCat.of K K)))).FullSubcategory :=
  have : Projective (ModuleCat.of K K) := (moduleCat_self_projective_and_injective K).1
  have : Injective (ModuleCat.of K K) := (moduleCat_self_projective_and_injective K).2
  derivedCategoryPerverseParityTiltingEquivalence (ModuleCat.of K K)

/-- **Concrete field specialization**: over any field `K`, `S = ModuleCat.of K K` in
`DerivedCategory (ModuleCat.{u} K)` unconditionally satisfies all even-tail and stalk-detection
hypotheses of the perverse parity--tilting equivalence (via Baer's criterion and
`Ideal.eq_bot_or_top`), with `S[0]` non-zero in both `normalizedPerverseParity` and
`perverseRingelTilting` and `S[0]⟦1⟧` a non-zero odd complex outside the heart belonging to neither
class. -/
theorem moduleCat_field_derived_realization (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] :
    let t : Triangulated.TStructure (DerivedCategory (ModuleCat.{u} K)) :=
      DerivedCategory.TStructure.t
    let H0 : DerivedCategory (ModuleCat.{u} K) ⥤ ModuleCat.{u} K :=
      DerivedCategory.homologyFunctor (ModuleCat.{u} K) 0
    let res : Unit → DerivedCategory (ModuleCat.{u} K) ⥤ DerivedCategory (ModuleCat.{u} K) :=
      fun _ ↦ 𝟭 (DerivedCategory (ModuleCat.{u} K))
    let dagger : Unit → ZMod 2 := fun _ ↦ 0
    let S₀ : DerivedCategory (ModuleCat.{u} K) :=
      DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K))
    let fam : Unit → DerivedCategory (ModuleCat.{u} K) := fun _ ↦ S₀
    (Triangle.mk (𝟙 S₀) (0 : S₀ ⟶ 0)
        (0 : (0 : DerivedCategory (ModuleCat.{u} K)) ⟶ S₀⟦(1 : ℤ)⟧) ∈
        distTriang (DerivedCategory (ModuleCat.{u} K)) ∧
      Triangle.mk (0 : (0 : DerivedCategory (ModuleCat.{u} K)) ⟶ S₀) (𝟙 S₀)
        (0 : S₀ ⟶ (0 : DerivedCategory (ModuleCat.{u} K))⟦(1 : ℤ)⟧) ∈
        distTriang (DerivedCategory (ModuleCat.{u} K))) ∧
    (t.IsGE (0 : DerivedCategory (ModuleCat.{u} K)) 2 ∧
      t.IsLE (0 : DerivedCategory (ModuleCat.{u} K)) (-2)) ∧
    ((∀ ⦃F : DerivedCategory (ModuleCat.{u} K)⦄, t.heart F → IsStarParity H0 res dagger F →
        ∀ (_ : Unit) (h : F ⟶ S₀⟦(1 : ℤ)⟧), h = 0) ∧
      (∀ ⦃F : DerivedCategory (ModuleCat.{u} K)⦄, t.heart F → IsShriekParity H0 res dagger F →
        ∀ (_ : Unit) (h : S₀ ⟶ F⟦(1 : ℤ)⟧), h = 0) ∧
      (∀ ⦃F : DerivedCategory (ModuleCat.{u} K)⦄, t.heart F →
        (∀ (_ : Unit) (h : F ⟶ S₀⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 res dagger F) ∧
      (∀ ⦃F : DerivedCategory (ModuleCat.{u} K)⦄, t.heart F →
        (∀ (_ : Unit) (h : S₀ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 res dagger F)) ∧
    normalizedPerverseParity t H0 res res dagger = perverseRingelTilting t fam fam ∧
    (¬ Limits.IsZero S₀ ∧
      normalizedPerverseParity t H0 res res dagger S₀ ∧
      perverseRingelTilting t fam fam S₀) ∧
    (¬ Limits.IsZero (S₀⟦(1 : ℤ)⟧) ∧
      IsOddComplex H0 res res dagger (S₀⟦(1 : ℤ)⟧) ∧
      ¬ t.heart (S₀⟦(1 : ℤ)⟧) ∧
      ¬ normalizedPerverseParity t H0 res res dagger (S₀⟦(1 : ℤ)⟧) ∧
      ¬ perverseRingelTilting t fam fam (S₀⟦(1 : ℤ)⟧)) := by
  have : Projective (ModuleCat.of K K) := (moduleCat_self_projective_and_injective K).1
  have : Injective (ModuleCat.of K K) := (moduleCat_self_projective_and_injective K).2
  exact derivedCategory_projInj_realization (not_isZero_moduleCat_self_of_field K)

end FieldSpecialization

end CategoryTheory
