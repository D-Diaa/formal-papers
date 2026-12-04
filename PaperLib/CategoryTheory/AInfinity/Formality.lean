/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.AInfinity.Minimal
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Formal
public import TauCeti.CategoryTheory.AInfinity.Transfer.Cohomology

import PaperLib.CategoryTheory.AInfinity.SingleObj
import TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.Affine.D.Four

/-!
# Categorical Formality, Minimal-Model Characterization, and Non-Formal Witnesses

This module develops categorical formality `PaperLib.AInfinityCategory.IsCategoricallyFormal` for
uncurved nonunital `A∞` categories over commutative rings, proves minimal formality criteria,
reflection along quasi-fully faithful bijective-on-objects `A∞` functors, Kadeishvili's
minimal-model characterization over fields, compatibility with single-object `A∞` categories, and
an explicit minimal strictly unital non-formal witness:

1. **Categorical formality, minimal criterion, reflection, and Kadeishvili characterization**:
   `IsCategoricallyFormal 𝒞` asks for a quasi-fully faithful `A∞` functor
   `ℱ : 𝒞 ⟶ 𝒞.cohomologyCategory` with bijective object map. Every minimal `A∞` category with
   `m n = 0` for `n ≥ 3` (including `𝒟.cohomologyCategory` and any DG category with zero
   differential) is categorically formal via a strict `A∞` isomorphism; a general minimal `A∞`
   category is categorically formal iff `A∞`-isomorphic to `𝒞.cohomologyCategory`; categorical
   formality is reflected along quasi-fully faithful bijective-on-objects `A∞` functors; and over a
   field `K`, `IsCategoricallyFormal 𝒞 ↔ IsCategoricallyFormal 𝒞.minimalModel ↔
   ∃ ℱ : AInfinityFunctor 𝒞.minimalModel 𝒞.cohomologyCategory, ℱ.IsIso`.
2. **Single-object compatibility and non-formal witness**:
   `IsCategoricallyFormal (AInfinitySingleObj.aInfinityCategory 𝒜) ↔ 𝒜.IsFormal`, and over any
   nontrivial commutative ring `R` with `[Invertible (2 : R)]`, the single-object category of the
   single-walk quartic loop deformation on the affine `D₄` zigzag algebra provides a minimal,
   strictly unital `A∞` category which is not categorically formal while its `cohomologyCategory`
   is minimal, strictly unital, and categorically formal.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AInfinityCategory.IsCategoricallyFormal`: categorical formality predicate for uncurved
  nonunital `A∞` categories.
* `PaperLib.AInfinityCategory.IsMinimal.toCohomologyStrictFunctor`: canonical strict `A∞`
  isomorphism `𝒞 ⟶ 𝒞.cohomologyCategory` for minimal `𝒞` with `m n = 0` (`n ≥ 3`).

## Main results

* `PaperLib.AInfinityCategory.isCategoricallyFormal_def`,
  `PaperLib.AInfinityCategory.IsMinimal.toCohomologyStrictFunctor_obj`,
  `PaperLib.AInfinityCategory.IsMinimal.homInclusion_toCohomologyStrictFunctor_map_apply`,
  `PaperLib.AInfinityCategory.IsMinimal.isIso_toCohomologyStrictFunctor`,
  `PaperLib.AInfinityCategory.IsMinimal.isCategoricallyFormal_of_m_eq_zero`,
  `PaperLib.AInfinityCategory.IsMinimal.isCategoricallyFormal_iff_exists_isIso`: unfolding
  characterization and minimal formality criteria.
* `PaperLib.AInfinityCategory.isCategoricallyFormal_cohomologyCategory`,
  `PaperLib.DGCategory.isCategoricallyFormal_toAInfinityCategory_of_dgDifferential_eq_zero`,
  `PaperLib.AInfinityCategory.IsCategoricallyFormal.of_isQuasiFullyFaithful_of_bijective`,
  `PaperLib.AInfinityCategory.isCategoricallyFormal_iff_of_isIso`: formality of cohomology
  categories and zero-differential DG categories, reflection, and isomorphism invariance.
* `PaperLib.AInfinityCategory.isCategoricallyFormal_iff_minimalModel`,
  `PaperLib.AInfinityCategory.isCategoricallyFormal_iff_exists_minimalModel_isIso`: Kadeishvili
  characterization of categorical formality over a field.
* `PaperLib.AInfinitySingleObj.isCategoricallyFormal_aInfinityCategory_iff`,
  `PaperLib.AInfinityCategory.exists_minimal_strictlyUnital_not_isCategoricallyFormal`:
  single-object formality equivalence and non-formal minimal strictly unital witness.

## References

* T. V. Kadeishvili, *The algebraic structure in the homology of an `A(∞)`-algebra*, Soobshch.
  Akad. Nauk Gruzin. SSR **108** (1982), no. 2, 249–252.
* T. V. Kadeishvili, *The structure of the `A(∞)`-algebra, and the Hochschild and Harrison
  cohomologies*, Trudy Tbiliss. Mat. Inst. **91** (1988), 19–27.
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology, Homotopy and
  Applications **3** (2001), no. 1, Sections 3.3, 3.4, and 7.
* P. Seidel, *Fukaya categories and Picard-Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2008, Chapter I.
* Y. Liu and Z. Wang, *A-infinity deformations of zigzag algebras via Ginzburg dg algebras*,
  arXiv:2301.06757, Section 4.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 1, 11, doi:10.1007/3-540-27950-4.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Chapter 1,
  ISBN 048680903X.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, ISBN 0-521-43500-5.

## Tags

A-infinity category, formality, minimal model, Kadeishvili theorem, quasi-fully faithful,
zigzag algebra
-/

public section

open TauCeti GradedLinearQuiver

namespace PaperLib

universe u₁ u₂ v₁ v₂ w

/-! ### Part 1: Categorical Formality, Minimal Criterion, and Reflection -/

namespace AInfinityCategory

section Formality

variable {R : Type w} [CommRing R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D]

/-- An `A∞` category `𝒞` is **categorically formal** if there exists a quasi-fully faithful `A∞`
functor `ℱ : 𝒞 ⟶ 𝒞.cohomologyCategory` whose object map `C → 𝒞.CohomologyQuiver` is bijective. -/
def IsCategoricallyFormal (𝒞 : TauCeti.AInfinityCategory R C) : Prop :=
  ∃ ℱ : AInfinityFunctor 𝒞 𝒞.cohomologyCategory,
    ℱ.IsQuasiFullyFaithful ∧ Function.Bijective ℱ.obj

/-- Unfolding characterization of `PaperLib.AInfinityCategory.IsCategoricallyFormal`. -/
theorem isCategoricallyFormal_def (𝒞 : TauCeti.AInfinityCategory R C) :
    IsCategoricallyFormal 𝒞 ↔
      ∃ ℱ : AInfinityFunctor 𝒞 𝒞.cohomologyCategory,
        ℱ.IsQuasiFullyFaithful ∧ Function.Bijective ℱ.obj :=
  Iff.rfl

private theorem isIso_exists_inv {ℬ : TauCeti.AInfinityCategory R C}
    {𝒞 : TauCeti.AInfinityCategory R D} {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsIso) :
    ∃ 𝒢 : AInfinityFunctor 𝒞 ℬ, 𝒢.IsIso :=
  let ⟨𝒢, h₁, h₂⟩ := (ℱ.isIso_def).1 hℱ
  ⟨𝒢, (𝒢.isIso_def).2 ⟨ℱ, h₂, h₁⟩⟩

namespace IsMinimal

variable {𝒞 : TauCeti.AInfinityCategory R C} (h𝒞 : 𝒞.IsMinimal)
include h𝒞

/-- For a minimal `A∞` category `𝒞` whose operations of arity `n ≥ 3` vanish, the canonical strict
`A∞` functor `𝒞 ⟶ 𝒞.cohomologyCategory` sending `X ↦ ⟨X⟩` and `f ↦ [f]`. -/
noncomputable def toCohomologyStrictFunctor (hm : ∀ n, 3 ≤ n → 𝒞.m n = 0) :
    AInfinityStrictFunctor 𝒞 𝒞.cohomologyCategory :=
  AInfinityStrictFunctor.ofHomDifferentialComp hm
    (fun _ hn ↦ 𝒞.cohomologyCategory_m_of_three_le hn)
    (fun X ↦ ⟨X⟩)
    (fun X Y ↦
      (TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra h𝒞 X Y).cohomologyEquiv.toLinearMap)
    (fun X Y {p f} hf ↦ by
      rw [TauCeti.AInfinityCategory.grading_cohomologyQuiver, LinearEquiv.coe_coe,
        (TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra h𝒞 X Y).cohomologyEquiv_apply]
      refine (𝒞.homAlgebra X Y).cohomologyClass_mem_cohomologyGrading_piece _ ?_
      rwa [TauCeti.AInfinityCategory.homAlgebra_grading])
    (fun X Y f ↦ by
      simp only [TauCeti.AInfinityCategory.IsMinimal.homDifferential_apply_eq_zero h𝒞,
        TauCeti.AInfinityCategory.homDifferential_cohomologyCategory, LinearMap.zero_apply,
        map_zero])
    (fun X Y Z g f ↦ by
      simp only [LinearEquiv.coe_coe, AInfinityAlgebra.IsMinimal.cohomologyEquiv_apply]
      exact (𝒞.cohomologyCategory_comp_cohomologyClass (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩)
        ((TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra h𝒞 Y Z).mem_cycles g)
        ((TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra h𝒞 X Y).mem_cycles f)).symm)

/-- Object map of `IsMinimal.toCohomologyStrictFunctor h𝒞 hm`. -/
@[simp]
theorem toCohomologyStrictFunctor_obj (hm : ∀ n, 3 ≤ n → 𝒞.m n = 0) (X : C) :
    (toCohomologyStrictFunctor h𝒞 hm).obj X = ⟨X⟩ := by
  rw [toCohomologyStrictFunctor, AInfinityStrictFunctor.ofHomDifferentialComp_obj]

/-- On Hom modules, `IsMinimal.toCohomologyStrictFunctor h𝒞 hm` sends each morphism `f` to its
cohomology class in `𝒞.cohomologyCategory`. -/
@[simp]
theorem homInclusion_toCohomologyStrictFunctor_map_apply (hm : ∀ n, 3 ≤ n → 𝒞.m n = 0) (X Y : C)
    (f : homModule (R := R) X Y) :
    homInclusion ((toCohomologyStrictFunctor h𝒞 hm).obj X)
        ((toCohomologyStrictFunctor h𝒞 hm).obj Y)
        ((toCohomologyStrictFunctor h𝒞 hm).map X Y f) =
      homInclusion (R := R) (C := 𝒞.CohomologyQuiver) ⟨X⟩ ⟨Y⟩
        ((𝒞.homAlgebra X Y).cohomologyClass
          ((TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra h𝒞 X Y).mem_cycles f)) :=
  congrArg (homInclusion (R := R) (C := 𝒞.CohomologyQuiver) ⟨X⟩ ⟨Y⟩)
    ((TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra h𝒞 X Y).cohomologyEquiv_apply f)

/-- `IsMinimal.toCohomologyStrictFunctor h𝒞 hm` is an `A∞` isomorphism. -/
theorem isIso_toCohomologyStrictFunctor (hm : ∀ n, 3 ≤ n → 𝒞.m n = 0) :
    (toCohomologyStrictFunctor h𝒞 hm).toAInfinityFunctor.IsIso := by
  refine ((toCohomologyStrictFunctor h𝒞 hm).isIso_toAInfinityFunctor_iff).2
    ⟨⟨fun X Y h ↦ congrArg TauCeti.AInfinityCategory.CohomologyQuiver.obj h,
      fun Y ↦ ⟨Y.obj, TauCeti.AInfinityCategory.CohomologyQuiver.ext rfl⟩⟩,
      fun X Y ↦ ?_⟩
  exact (TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra h𝒞 X Y).cohomologyEquiv.bijective

/-- **Minimal formality with vanishing higher operations**: every minimal `A∞` category `𝒞` with
`m n = 0` for all `n ≥ 3` is categorically formal. -/
theorem isCategoricallyFormal_of_m_eq_zero (hm : ∀ n, 3 ≤ n → 𝒞.m n = 0) :
    IsCategoricallyFormal 𝒞 := by
  have hIso := isIso_toCohomologyStrictFunctor h𝒞 hm
  exact ⟨(toCohomologyStrictFunctor h𝒞 hm).toAInfinityFunctor,
    hIso.isQuasiFullyFaithful, hIso.obj_bijective⟩

/-- **Minimal formality criterion**: a minimal `A∞` category `𝒞` is categorically formal if and
only if `𝒞` is `A∞`-isomorphic to `𝒞.cohomologyCategory`. -/
theorem isCategoricallyFormal_iff_exists_isIso :
    IsCategoricallyFormal 𝒞 ↔ ∃ ℱ : AInfinityFunctor 𝒞 𝒞.cohomologyCategory, ℱ.IsIso := by
  rw [isCategoricallyFormal_def]
  refine exists_congr fun ℱ ↦ ?_
  exact (ℱ.isIso_iff_isQuasiFullyFaithful_and_obj_bijective h𝒞 𝒞.isMinimal_cohomologyCategory).symm

end IsMinimal

/-- For any `A∞` category `𝒞`, its strict cohomology category `𝒞.cohomologyCategory` is
categorically formal. -/
@[simp]
theorem isCategoricallyFormal_cohomologyCategory (𝒞 : TauCeti.AInfinityCategory R C) :
    IsCategoricallyFormal 𝒞.cohomologyCategory :=
  IsMinimal.isCategoricallyFormal_of_m_eq_zero 𝒞.isMinimal_cohomologyCategory
    fun _ hn ↦ 𝒞.cohomologyCategory_m_of_three_le hn

/-- **Reflection of categorical formality**: if `ℱ : ℬ ⟶ 𝒞` is quasi-fully faithful with bijective
object map and `𝒞` is categorically formal, then `ℬ` is categorically formal. -/
theorem IsCategoricallyFormal.of_isQuasiFullyFaithful_of_bijective
    {ℬ : TauCeti.AInfinityCategory R C} {𝒞 : TauCeti.AInfinityCategory R D}
    {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsQuasiFullyFaithful) (hobj : Function.Bijective ℱ.obj)
    (h𝒞 : IsCategoricallyFormal 𝒞) : IsCategoricallyFormal ℬ := by
  obtain ⟨𝒢, h𝒢, h𝒢_obj⟩ := h𝒞
  obtain ⟨ℋ_inv, hℋ_iso⟩ := isIso_exists_inv (hℱ.isIso_mapCohomologyCategory hobj)
  refine ⟨ℋ_inv.comp (𝒢.comp ℱ), hℋ_iso.isQuasiFullyFaithful.comp (h𝒢.comp hℱ), ?_⟩
  exact hℋ_iso.obj_bijective.comp (h𝒢_obj.comp hobj)

/-- **Invariance of categorical formality under `A∞` isomorphisms**: if `ℱ : ℬ ⟶ 𝒞` is an `A∞`
isomorphism, then `ℬ` is categorically formal if and only if `𝒞` is categorically formal. -/
theorem isCategoricallyFormal_iff_of_isIso {ℬ : TauCeti.AInfinityCategory R C}
    {𝒞 : TauCeti.AInfinityCategory R D} {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsIso) :
    IsCategoricallyFormal ℬ ↔ IsCategoricallyFormal 𝒞 := by
  obtain ⟨𝒢, h𝒢⟩ := isIso_exists_inv hℱ
  exact ⟨fun hℬ ↦ hℬ.of_isQuasiFullyFaithful_of_bijective h𝒢.isQuasiFullyFaithful
      h𝒢.obj_bijective,
    fun h𝒞 ↦ h𝒞.of_isQuasiFullyFaithful_of_bijective hℱ.isQuasiFullyFaithful hℱ.obj_bijective⟩

end Formality

end AInfinityCategory

namespace DGCategory

/-- The `A∞` category associated to any differential graded category with vanishing differential is
categorically formal. -/
theorem isCategoricallyFormal_toAInfinityCategory_of_dgDifferential_eq_zero
    {R : Type v₁} [CommRing R] {C : Type u₁} [TauCeti.DGCategory R C]
    (hd : ∀ (X Y : C) (n : ℤ), dgDifferential R (X := X) (Y := Y) n = 0) :
    AInfinityCategory.IsCategoricallyFormal (TauCeti.DGCategory.toAInfinityCategory R C) :=
  AInfinityCategory.IsMinimal.isCategoricallyFormal_of_m_eq_zero
    ((TauCeti.DGCategory.isMinimal_toAInfinityCategory_iff).2 hd)
    fun _ hn ↦ TauCeti.DGCategory.toAInfinityCategory_m_of_three_le hn

end DGCategory

/-! ### Part 2: Kadeishvili Characterization of Categorical Formality over a Field -/

namespace AInfinityCategory

section FieldMinimalModel

variable {K : Type w} [Field K] {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} K C]
  (𝒞 : TauCeti.AInfinityCategory K C)

/-- Over a field `K`, the strict cohomology category of `𝒞.minimalModel` is strictly
`A∞`-isomorphic to `𝒞.cohomologyCategory` via the canonical identification of `𝒞.minimalModel`'s
Hom spaces with their zero-differential cohomologies. -/
private noncomputable def cohomologyCategoryToMinimalModelCohomology :
    AInfinityStrictFunctor 𝒞.cohomologyCategory 𝒞.minimalModel.cohomologyCategory :=
  AInfinityStrictFunctor.ofHomDifferentialComp
    (fun _ hn ↦ 𝒞.cohomologyCategory_m_of_three_le hn)
    (fun _ hn ↦ 𝒞.minimalModel.cohomologyCategory_m_of_three_le hn)
    (fun X ↦ ⟨X⟩)
    (fun X Y ↦
      (TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra
        𝒞.isMinimal_minimalModel X Y).cohomologyEquiv.toLinearMap)
    (fun X Y {p a} ha ↦ by
      rw [TauCeti.AInfinityCategory.grading_cohomologyQuiver, LinearEquiv.coe_coe,
        (TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra
          𝒞.isMinimal_minimalModel X Y).cohomologyEquiv_apply]
      refine (𝒞.minimalModel.homAlgebra X Y).cohomologyClass_mem_cohomologyGrading_piece _ ?_
      rw [TauCeti.AInfinityCategory.homAlgebra_grading]
      exact ha)
    (fun _ _ _ ↦ by
      simp only [TauCeti.AInfinityCategory.homDifferential_cohomologyCategory,
        LinearMap.zero_apply, map_zero])
    (fun X Y Z g f ↦ by
      obtain ⟨g₀, hg₀, rfl⟩ := (𝒞.homAlgebra Y.obj Z.obj).exists_cohomologyClass_eq g
      obtain ⟨f₀, hf₀, rfl⟩ := (𝒞.homAlgebra X.obj Y.obj).exists_cohomologyClass_eq f
      simp only [TauCeti.AInfinityCategory.cohomologyCategory_comp_cohomologyClass,
        LinearEquiv.coe_coe, AInfinityAlgebra.IsMinimal.cohomologyEquiv_apply]
      have hrhs := 𝒞.minimalModel.cohomologyCategory_comp_cohomologyClass
        (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩)
        ((TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra
          𝒞.isMinimal_minimalModel Y Z).mem_cycles
          ((𝒞.homAlgebra Y.obj Z.obj).cohomologyClass hg₀))
        ((TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra
          𝒞.isMinimal_minimalModel X Y).mem_cycles
          ((𝒞.homAlgebra X.obj Y.obj).cohomologyClass hf₀))
      refine Eq.trans ?_ hrhs.symm
      exact (𝒞.minimalModel.homAlgebra X Z).cohomologyClass_congr _ _
        (𝒞.comp_minimalModel_cohomologyClass hg₀ hf₀).symm)

private theorem isIso_cohomologyCategoryToMinimalModelCohomology :
    (cohomologyCategoryToMinimalModelCohomology 𝒞).toAInfinityFunctor.IsIso := by
  refine ((cohomologyCategoryToMinimalModelCohomology 𝒞).isIso_toAInfinityFunctor_iff).2
    ⟨⟨fun X Y h ↦ congrArg TauCeti.AInfinityCategory.CohomologyQuiver.obj h,
      fun Y ↦ ⟨Y.obj, TauCeti.AInfinityCategory.CohomologyQuiver.ext rfl⟩⟩,
      fun X Y ↦ ?_⟩
  exact (TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra
    𝒞.isMinimal_minimalModel X Y).cohomologyEquiv.bijective

/-- **Formality invariance under homological transfer onto minimal models**: over a field `K`, an
`A∞` category `𝒞` is categorically formal if and only if its minimal model `𝒞.minimalModel` is
categorically formal. -/
theorem isCategoricallyFormal_iff_minimalModel :
    IsCategoricallyFormal 𝒞 ↔ IsCategoricallyFormal 𝒞.minimalModel := by
  refine ⟨fun h𝒞 ↦ ?_, fun hM ↦ ?_⟩
  · refine h𝒞.of_isQuasiFullyFaithful_of_bijective 𝒞.isQuasiFullyFaithful_minimalModelInclusion ?_
    have h_eq : 𝒞.minimalModelInclusion.obj = 𝒞.cohomologyQuiverEquiv :=
      funext fun X ↦ (𝒞.minimalModelInclusion_obj X).trans (𝒞.cohomologyQuiverEquiv_apply X).symm
    rw [h_eq]
    exact 𝒞.cohomologyQuiverEquiv.bijective
  · refine hM.of_isQuasiFullyFaithful_of_bijective 𝒞.isQuasiFullyFaithful_minimalModelProjection ?_
    have h_eq : 𝒞.minimalModelProjection.obj = 𝒞.cohomologyQuiverEquiv.symm :=
      funext fun X ↦
        (𝒞.minimalModelProjection_obj X).trans (𝒞.cohomologyQuiverEquiv_symm_apply X).symm
    rw [h_eq]
    exact 𝒞.cohomologyQuiverEquiv.symm.bijective

/-- **Kadeishvili characterization of categorical formality**: over a field `K`, an `A∞` category
`𝒞` is categorically formal if and only if its minimal model `𝒞.minimalModel` is `A∞`-isomorphic to
`𝒞.cohomologyCategory`. -/
theorem isCategoricallyFormal_iff_exists_minimalModel_isIso :
    IsCategoricallyFormal 𝒞 ↔
      ∃ ℱ : AInfinityFunctor 𝒞.minimalModel 𝒞.cohomologyCategory, ℱ.IsIso := by
  rw [isCategoricallyFormal_iff_minimalModel 𝒞,
    IsMinimal.isCategoricallyFormal_iff_exists_isIso 𝒞.isMinimal_minimalModel]
  have hS : (cohomologyCategoryToMinimalModelCohomology 𝒞).toAInfinityFunctor.IsIso :=
    isIso_cohomologyCategoryToMinimalModelCohomology 𝒞
  obtain ⟨𝒢, h𝒢⟩ := isIso_exists_inv hS
  exact ⟨fun ⟨ℱ, hℱ⟩ ↦ ⟨𝒢.comp ℱ, h𝒢.comp hℱ⟩,
    fun ⟨ℱ, hℱ⟩ ↦
      ⟨(cohomologyCategoryToMinimalModelCohomology 𝒞).toAInfinityFunctor.comp ℱ, hS.comp hℱ⟩⟩

end FieldMinimalModel

end AInfinityCategory

/-! ### Part 3: Single-Object Formality Compatibility and Non-Formal Witness -/

namespace AInfinitySingleObj

section SingleObjFormality

open TauCeti.AInfinitySingleObj

variable {R : Type w} [CommRing R] {A : Type v₁} [AddCommGroup A] [Module R A]
  (𝒜 : AInfinityAlgebra R A)

/-- In the single-object category `ℬ = aInfinityCategory 𝒜`, every Hom sub-`A∞` algebra
`ℬ.homAlgebra X Y` has underlying module `A` and coincides with `𝒜`. -/
private theorem homAlgebra_aInfinityCategory_eq (X Y : TauCeti.AInfinitySingleObj 𝒜) :
    (aInfinityCategory 𝒜).homAlgebra X Y = 𝒜 := by
  obtain rfl : X = star 𝒜 := Subsingleton.elim _ _
  obtain rfl : Y = star 𝒜 := Subsingleton.elim _ _
  refine AInfinityAlgebra.ext ((aInfinityCategory 𝒜).homAlgebra_grading _ _) (funext fun n ↦ ?_)
  refine MultilinearMap.ext fun x ↦ ?_
  apply homInclusion_injective (R := R) (C := TauCeti.AInfinitySingleObj 𝒜) (star 𝒜) (star 𝒜)
  rw [(aInfinityCategory 𝒜).homInclusion_m_homAlgebra]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [AInfinityAlgebra.m_zero, zero_apply, map_zero]
  · have hmem := (aInfinityCategory 𝒜).m_homInclusion_mem_range (star 𝒜) (star 𝒜) hn x
    rw [← homInclusion_homProjection_of_mem_range hmem,
      homProjection_m_homInclusion_aInfinityCategory 𝒜 (fun _ ↦ star 𝒜) x]

private def castCohomologyEquiv : ∀ {𝒜₁ 𝒜₂ : AInfinityAlgebra R A}, 𝒜₁ = 𝒜₂ →
    𝒜₁.Cohomology ≃ₗ[R] 𝒜₂.Cohomology
  | _, _, rfl => LinearEquiv.refl R _

private theorem castCohomologyEquiv_mem : ∀ {𝒜₁ 𝒜₂ : AInfinityAlgebra R A} (h : 𝒜₁ = 𝒜₂)
    {p : ℤ} {c : 𝒜₁.Cohomology},
    c ∈ 𝒜₁.cohomologyGrading.piece p →
    castCohomologyEquiv h c ∈ 𝒜₂.cohomologyGrading.piece p
  | _, _, rfl, _, _, hc => hc

private theorem castCohomologyEquiv_cohomologyClass_mul : ∀ {𝒜₁ 𝒜₂ : AInfinityAlgebra R A}
    (h : 𝒜₁ = 𝒜₂) {u v w : A} (hu : u ∈ 𝒜₁.cycles) (hv : v ∈ 𝒜₁.cycles)
    (hw : w ∈ 𝒜₁.cycles), w = 𝒜₁.m 2 ![u, v] →
    castCohomologyEquiv h (𝒜₁.cohomologyClass hw) =
      castCohomologyEquiv h (𝒜₁.cohomologyClass hu) *
        castCohomologyEquiv h (𝒜₁.cohomologyClass hv)
  | _, _, rfl, _, _, _, hu, hv, hw, hw_eq => by
    simp only [castCohomologyEquiv, LinearEquiv.refl_apply,
      AInfinityAlgebra.cohomology_mul_eq_cohomologyMul,
      AInfinityAlgebra.cohomologyMul_cohomologyClass]
    exact AInfinityAlgebra.cohomologyClass_congr _ _ _ hw_eq

/-- The strict cohomology category `(aInfinityCategory 𝒜).cohomologyCategory` is strictly
`A∞`-isomorphic to `aInfinityCategory 𝒜.cohomologyAInfinityAlgebra`. -/
private noncomputable def cohomologyCategoryToSingleObjStrictFunctor :
    AInfinityStrictFunctor (aInfinityCategory 𝒜).cohomologyCategory
      (aInfinityCategory 𝒜.cohomologyAInfinityAlgebra) :=
  let ℬ := aInfinityCategory 𝒜
  AInfinityStrictFunctor.ofHomDifferentialComp
    (fun _ hn ↦ ℬ.cohomologyCategory_m_of_three_le hn)
    (fun _ hn ↦ by
      refine MultilinearMap.ext fun x ↦ ?_
      rw [toAInfinityAlgebra_aInfinityCategory, AInfinityAlgebra.map_m_apply,
        𝒜.cohomologyAInfinityAlgebra_m_of_three_le hn, zero_apply, map_zero, zero_apply])
    (fun _ ↦ star 𝒜.cohomologyAInfinityAlgebra)
    (fun X Y ↦ (castCohomologyEquiv (homAlgebra_aInfinityCategory_eq 𝒜 X.obj Y.obj)).toLinearMap)
    (fun X Y {p c} hc ↦ by
      rw [TauCeti.AInfinityCategory.grading_cohomologyQuiver] at hc
      change castCohomologyEquiv (homAlgebra_aInfinityCategory_eq 𝒜 X.obj Y.obj) c ∈
        𝒜.cohomologyAInfinityAlgebra.grading.piece p
      rw [𝒜.cohomologyAInfinityAlgebra_grading]
      exact castCohomologyEquiv_mem (homAlgebra_aInfinityCategory_eq 𝒜 X.obj Y.obj) hc)
    (fun X Y c ↦ by
      rw [ℬ.homDifferential_cohomologyCategory, LinearMap.zero_apply, map_zero,
        homDifferential_aInfinityCategory, 𝒜.cohomologyAInfinityAlgebra_m_one_apply])
    (fun X Y Z g f ↦ by
      obtain ⟨rfl⟩ : X = ⟨star 𝒜⟩ :=
        TauCeti.AInfinityCategory.CohomologyQuiver.ext (Subsingleton.elim _ _)
      obtain ⟨rfl⟩ : Y = ⟨star 𝒜⟩ :=
        TauCeti.AInfinityCategory.CohomologyQuiver.ext (Subsingleton.elim _ _)
      obtain ⟨rfl⟩ : Z = ⟨star 𝒜⟩ :=
        TauCeti.AInfinityCategory.CohomologyQuiver.ext (Subsingleton.elim _ _)
      let e := castCohomologyEquiv (homAlgebra_aInfinityCategory_eq 𝒜 (star 𝒜) (star 𝒜))
      obtain ⟨g₀, hg₀, rfl⟩ := (ℬ.homAlgebra (star 𝒜) (star 𝒜)).exists_cohomologyClass_eq g
      obtain ⟨f₀, hf₀, rfl⟩ := (ℬ.homAlgebra (star 𝒜) (star 𝒜)).exists_cohomologyClass_eq f
      have hcomp_c := ℬ.cohomologyCategory_comp_cohomologyClass
        (X := ⟨star 𝒜⟩) (Y := ⟨star 𝒜⟩) (Z := ⟨star 𝒜⟩) hg₀ hf₀
      have hrhs : (aInfinityCategory 𝒜.cohomologyAInfinityAlgebra).comp
          (star 𝒜.cohomologyAInfinityAlgebra) (star 𝒜.cohomologyAInfinityAlgebra)
          (star 𝒜.cohomologyAInfinityAlgebra)
          (e.toLinearMap ((ℬ.homAlgebra (star 𝒜) (star 𝒜)).cohomologyClass hg₀))
          (e.toLinearMap ((ℬ.homAlgebra (star 𝒜) (star 𝒜)).cohomologyClass hf₀)) =
          e ((ℬ.homAlgebra (star 𝒜) (star 𝒜)).cohomologyClass hg₀) *
            e ((ℬ.homAlgebra (star 𝒜) (star 𝒜)).cohomologyClass hf₀) := by
        rw [comp_aInfinityCategory, 𝒜.cohomologyAInfinityAlgebra_m_two_apply]
        rfl
      rw [hcomp_c, hrhs, LinearEquiv.coe_coe]
      refine castCohomologyEquiv_cohomologyClass_mul
        (homAlgebra_aInfinityCategory_eq 𝒜 (star 𝒜) (star 𝒜)) hg₀ hf₀
        (ℬ.comp_mem_homAlgebra_cycles hg₀ hf₀) ?_
      apply homInclusion_injective (R := R) (C := TauCeti.AInfinitySingleObj 𝒜) (star 𝒜) (star 𝒜)
      rw [ℬ.homInclusion_m_homAlgebra, ℬ.homInclusion_comp]
      congr 1; funext i; fin_cases i <;> rfl)

private theorem isIso_cohomologyCategoryToSingleObjStrictFunctor :
    (cohomologyCategoryToSingleObjStrictFunctor 𝒜).toAInfinityFunctor.IsIso := by
  have hobj_bij : Function.Bijective (cohomologyCategoryToSingleObjStrictFunctor 𝒜).obj :=
    ⟨fun _ _ _ ↦ TauCeti.AInfinityCategory.CohomologyQuiver.ext (Subsingleton.elim _ _),
      fun _ ↦ ⟨⟨star 𝒜⟩, Subsingleton.elim _ _⟩⟩
  refine ((cohomologyCategoryToSingleObjStrictFunctor 𝒜).isIso_toAInfinityFunctor_iff).2
    ⟨hobj_bij, fun X Y ↦ ?_⟩
  exact (castCohomologyEquiv (homAlgebra_aInfinityCategory_eq 𝒜 X.obj Y.obj)).bijective

/-- **Single-object formality compatibility**: an `A∞` algebra `𝒜` is formal if and only if its
single-object `A∞` category `AInfinitySingleObj.aInfinityCategory 𝒜` is categorically formal. -/
@[simp]
theorem isCategoricallyFormal_aInfinityCategory_iff :
    AInfinityCategory.IsCategoricallyFormal (aInfinityCategory 𝒜) ↔ 𝒜.IsFormal := by
  let ℬ := aInfinityCategory 𝒜
  let ℋ := aInfinityCategory 𝒜.cohomologyAInfinityAlgebra
  let S := (cohomologyCategoryToSingleObjStrictFunctor 𝒜).toAInfinityFunctor
  have hS : S.IsIso := isIso_cohomologyCategoryToSingleObjStrictFunctor 𝒜
  obtain ⟨S_inv, hS_inv_iso⟩ := AInfinityCategory.isIso_exists_inv hS
  have hstep₁ : AInfinityCategory.IsCategoricallyFormal ℬ ↔
      ∃ ℱ : AInfinityFunctor ℬ ℋ, ℱ.IsQuasiFullyFaithful := by
    rw [AInfinityCategory.isCategoricallyFormal_def]
    refine ⟨fun ⟨ℱ₀, hqff, _⟩ ↦ ⟨S.comp ℱ₀, hS.isQuasiFullyFaithful.comp hqff⟩,
      fun ⟨ℱ, hqff⟩ ↦ ⟨S_inv.comp ℱ, hS_inv_iso.isQuasiFullyFaithful.comp hqff, ?_⟩⟩
    have hℱ_bij : Function.Bijective ℱ.obj :=
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨star 𝒜, Subsingleton.elim _ _⟩⟩
    exact hS_inv_iso.obj_bijective.comp hℱ_bij
  rw [hstep₁, AInfinityAlgebra.isFormal_def]
  refine ⟨fun ⟨ℱ, hqff⟩ ↦ ⟨ℱ.toAInfinityHomSingleObj, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.toFunctor, (AInfinityHom.isQuasiFullyFaithful_toFunctor_iff f).2 hf⟩⟩
  exact (AInfinityHom.isQuasiFullyFaithful_toFunctor_iff ℱ.toAInfinityHomSingleObj).1
    (by rwa [AInfinityFunctor.toFunctor_toAInfinityHomSingleObj])

end SingleObjFormality

end AInfinitySingleObj

namespace AInfinityCategory

/-- **Non-formal minimal strictly unital `A∞` category witness**: over every nontrivial commutative
ring `R` in which `2` is invertible, there exists a minimal, strictly unital `A∞` category `𝒞` over
`R` which is *not* categorically formal, whereas its strict cohomology category
`𝒞.cohomologyCategory` is minimal, strictly unital, and categorically formal. -/
theorem exists_minimal_strictlyUnital_not_isCategoricallyFormal
    (R : Type w) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ∃ (C : Type) (_ : GradedLinearQuiver.{0, w, w} R C) (𝒞 : TauCeti.AInfinityCategory R C),
      𝒞.IsMinimal ∧ 𝒞.StrictlyUnital ∧ ¬ IsCategoricallyFormal 𝒞 ∧
      𝒞.cohomologyCategory.IsMinimal ∧ 𝒞.cohomologyCategory.StrictlyUnital ∧
      IsCategoricallyFormal 𝒞.cohomologyCategory := by
  let A_zig := nonisolatedZigzagQuotient R (AffineDynkinType.D 4).graph
  let 𝒜 : AInfinityAlgebra R A_zig := zigzagLoopAInfinityAlgebra
    (AffineDynkinType.exists_adj_graph (t := .D 4) (by decide))
    (Finsupp.single liuWangAffineD4Walk (1 : R))
    (fst_eq_snd_of_mem_support_single_liuWangAffineD4Walk (1 : R))
  let 𝒞 := TauCeti.AInfinitySingleObj.aInfinityCategory 𝒜
  have hmin𝒜 : 𝒜.IsMinimal := isMinimal_zigzagLoopAInfinityAlgebra _ _
  have hunit𝒜 : 𝒜.StrictUnit (1 : A_zig) := strictUnit_one_zigzagLoopAInfinityAlgebra _ _
  have hmin𝒞 : 𝒞.IsMinimal := (TauCeti.AInfinitySingleObj.isMinimal_aInfinityCategory_iff 𝒜).2 hmin𝒜
  have hunit𝒞 : 𝒞.StrictUnit (fun _ ↦ (1 : A_zig)) := TauCeti.AInfinitySingleObj.strictUnit 𝒜 hunit𝒜
  refine ⟨TauCeti.AInfinitySingleObj 𝒜, inferInstance, 𝒞, hmin𝒞, ⟨_, hunit𝒞⟩, ?_,
    𝒞.isMinimal_cohomologyCategory, ⟨_, hunit𝒞.cohomologicalUnits.strictUnit_cohomologyCategory⟩,
    isCategoricallyFormal_cohomologyCategory 𝒞⟩
  rw [AInfinitySingleObj.isCategoricallyFormal_aInfinityCategory_iff]
  exact not_isFormal_zigzagLoopAInfinityAlgebra_liuWangAffineD4Walk

end AInfinityCategory

end PaperLib
