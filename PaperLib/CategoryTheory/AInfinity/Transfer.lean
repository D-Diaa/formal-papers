/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.AInfinity.Homotopy
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Homotopy
public import TauCeti.CategoryTheory.AInfinity.Transfer.Cohomology

import PaperLib.CategoryTheory.AInfinity.Unital

/-!
# Categorical Homological Perturbation Retraction and Transfer Homotopy

Let `𝒞` be an `A∞` category on a graded linear quiver `C` over a commutative ring `R`, let
`e : D ≃ C` be a bijection of objects, and let `c = (i, p, h)` be a homogeneous special contraction
of `(TotalHom R C, m₁)` onto `(TotalHom R D, d_D)` which is compatible with the Hom modules along
`e`. Homological perturbation transfers the `A∞` category structure to `𝒞.transfer e c …` on `D`
together with the extending functor `ℐ = 𝒞.transferInclusion e c …` and projection functor
`𝒫 = 𝒞.transferProjection e c …`.

This module upgrades the total-algebra perturbation homotopy equivalence of
`TauCeti.AInfinityAlgebra.transferHomotopy` to the categorical level and constructs a nontrivial
witness of distinct homotopic parallel `A∞` functors:

1. **Strict categorical retraction**:
   `PaperLib.AInfinityCategory.transferProjection_comp_transferInclusion` proves that the projection
   functor is a strict left inverse to the extending functor, `𝒫 ∘ ℐ = AInfinityFunctor.id _`.
2. **Path-compatible categorical transfer homotopy**:
   `PaperLib.AInfinityCategory.isWordPathCompatible_taylor_transferHomotopy` proves that the
   perturbed tensor-trick homotopy `K - K X K` has word-path-compatible Taylor components along
   `id`, and `PaperLib.AInfinityCategory.transferFunctorHomotopy` transports it to a functor
   homotopy `id_𝒞 ⇒ ℐ ∘ 𝒫` whose unary Hom component restricts `c.homotopy`
   (`PaperLib.AInfinityCategory.homInclusion_homComponent_transferFunctorHomotopy`).
3. **Minimal-model specialization over a field**:
   `PaperLib.AInfinityCategory.minimalModelProjection_comp_minimalModelInclusion` and
   `PaperLib.AInfinityCategory.minimalModelFunctorHomotopy` specialize the retraction and homotopy
   to Kadeishvili's minimal model `𝒞.minimalModel` on `CohomologyQuiver`.
4. **Nontrivial witness**:
   `PaperLib.AInfinityFunctor.exists_ne_and_nonempty_homotopy` constructs, over any `[CommRing R]`
   with `[Nontrivial R]`, a contractible two-term one-object `A∞` category and two distinct
   parallel functors `ℱ ≠ 𝒢` connected by an `AInfinityFunctor.Homotopy`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AInfinityCategory.transferFunctorHomotopy`: categorical transfer homotopy
  `id_𝒞 ⇒ ℐ ∘ 𝒫` induced by the perturbed tensor-trick homotopy `K - K X K`.
* `PaperLib.AInfinityCategory.minimalModelFunctorHomotopy`: specialization of the categorical
  transfer homotopy to Kadeishvili's minimal model over a field.

## Main results

* `PaperLib.AInfinityCategory.isWordPathCompatible_taylor_transferHomotopy`: word-path-compatibility
  of the perturbed tensor-trick homotopy `K - K X K`.
* `PaperLib.AInfinityCategory.transferProjection_comp_transferInclusion`: strict categorical
  retraction `𝒫 ∘ ℐ = id`.
* `PaperLib.AInfinityCategory.id_obj_eq_transferInclusion_comp_transferProjection_obj`: equality of
  object maps between `id_𝒞` and `ℐ ∘ 𝒫`.
* `PaperLib.AInfinityCategory.homInclusion_homComponent_transferFunctorHomotopy`: unary
  identification of `transferFunctorHomotopy` with `c.homotopy`.
* `PaperLib.AInfinityCategory.minimalModelProjection_comp_minimalModelInclusion`,
  `PaperLib.AInfinityCategory.id_obj_eq_minimalModelInclusion_comp_minimalModelProjection_obj`,
  `PaperLib.AInfinityCategory.homComponent_minimalModelFunctorHomotopy`: minimal-model retraction,
  object equality, and unary homotopy identification over a field.
* `PaperLib.AInfinityFunctor.exists_ne_and_nonempty_homotopy`: witness of distinct parallel `A∞`
  functors connected by a functor homotopy over any nontrivial commutative ring.

## References

* T. V. Kadeishvili, *On the homology theory of fibre spaces*, Russian Mathematical Surveys
  **35** (1980), no. 3, 231–238, doi:10.1070/rm1980v035n03abeh001842, arXiv:math/0504437.
* K. Lefèvre-Hasegawa, *Sur les `A∞`-catégories*, Ph.D. thesis, Université Paris 7, 2003,
  arXiv:math/0310337.
* M. Markl, *Transferring `A∞` (strongly homotopy associative) structures*, Rend. Circ. Mat.
  Palermo (2) Suppl. **79** (2006), 139–151, arXiv:math/0401007.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2008, Chapter I, doi:10.4171/063.

## Tags

A-infinity category, homological perturbation, transfer homotopy, minimal model,
Kadeishvili theorem
-/

public section

open TauCeti

namespace PaperLib

/-! ### Categorical homological perturbation retraction, transfer homotopy, and witness -/

namespace AInfinityCategory

section TransferHomotopy

open GradedLinearQuiver GradedLinearQuiver.InducedQuiver ReducedTensorWords

universe u₁ u₂ v₁ v₂ w

variable {R : Type w} [CommRing R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D]

section GeneralContraction

variable (𝒞 : TauCeti.AInfinityCategory R C) (e : D ≃ C) {dD : Module.End R (TotalHom R D)}
  (c : LinearSpecialContraction 𝒞.differential dD)
  (hh : LinearMap.IsHomogeneous c.homotopy 𝒞.grading.piece 𝒞.grading.piece (-1))
  (hincl : LinearMap.IsHomogeneous c.incl (totalGrading R D).piece 𝒞.grading.piece 0)
  (hproj : LinearMap.IsHomogeneous c.proj 𝒞.grading.piece (totalGrading R D).piece 0)
  (hc : c.IsHomCompatible e)

include hc in
private theorem transfer_reducedTensorWordsHomotopy_mem
    {S : Submodule R (ReducedTensorWords R (TotalHom R C))}
    (hS : S = nonComposableWords R C ∨ ∃ U V, S = composableWords R U V)
    {z : ReducedTensorWords R (TotalHom R C)} (hz : z ∈ S) :
    c.reducedTensorWordsHomotopy (𝒞.grading.shift 1) z ∈ S := by
  rw [𝒞.grading_eq]
  rcases hS with rfl | ⟨U, V, rfl⟩
  · exact c.reducedTensorWordsHomotopy_mem_nonComposableWords hc.homotopy_homInclusion_mem
      hc.incl_proj_homInclusion_mem 1 hz
  · exact c.reducedTensorWordsHomotopy_mem_composableWords hc.homotopy_homInclusion_mem
      hc.incl_proj_homInclusion_mem 1 hz

include hc in
private theorem transfer_perturbationSeries_mem
    {S : Submodule R (ReducedTensorWords R (TotalHom R C))}
    (hS : S = nonComposableWords R C ∨ ∃ U V, S = composableWords R U V)
    {z : ReducedTensorWords R (TotalHom R C)} (hz : z ∈ S) :
    (𝒞.barTensorTrick c hh hincl hproj).perturbationSeries 𝒞.higherBarDifferential z ∈ S := by
  have hδ : ∀ y ∈ S, 𝒞.higherBarDifferential y ∈ S := by
    rcases hS with rfl | ⟨U, V, rfl⟩
    · exact fun _ hy ↦ 𝒞.higherBarDifferential_mem_nonComposableWords hy
    · exact fun _ hy ↦ 𝒞.higherBarDifferential_mem_composableWords hy
  obtain ⟨k, hk⟩ := 𝒞.exists_pow_higherBarDifferential_comp_homotopy_eq_zero c
    (𝒞.higherBarDifferential z)
  refine LinearSpecialContraction.perturbationSeries_mem
    (𝒞.barTensorTrick c hh hincl hproj) 𝒞.higherBarDifferential
    (S := S.toAddSubgroup) hδ (fun y hy ↦ ?_) hz (k := k) ?_
  · rw [AInfinityAlgebra.barTensorTrick_homotopy]
    exact transfer_reducedTensorWordsHomotopy_mem 𝒞 e c hc hS hy
  · rwa [AInfinityAlgebra.barTensorTrick_homotopy, Module.End.mul_eq_comp]

include hc in
/-- **The perturbed tensor-trick homotopy `K - K X K` of categorical transfer is path-compatible**:
its Taylor map sends composable words from `U` to `V` to morphisms `U ⟶ V` and non-composable words
to zero. -/
theorem isWordPathCompatible_taylor_transferHomotopy :
    IsWordPathCompatible id
      (𝒞.toAInfinityAlgebra.transferHomotopy c hh hincl hproj).taylor where
  mem_range_of_mem_composableWords {U V} {w} hw := by
    have hK := transfer_reducedTensorWordsHomotopy_mem 𝒞 e c hc (Or.inr ⟨U, V, rfl⟩) hw
    have hKXK := transfer_reducedTensorWordsHomotopy_mem 𝒞 e c hc (Or.inr ⟨U, V, rfl⟩)
      (transfer_perturbationSeries_mem 𝒞 e c hh hincl hproj hc (Or.inr ⟨U, V, rfl⟩) hK)
    rw [AInfinityAlgebra.taylor_transferHomotopy, LinearMap.comp_apply, LinearMap.sub_apply]
    exact isWordPathCompatible_letter.mem_range_of_mem_composableWords
      (Submodule.sub_mem _ hK hKXK)
  eq_zero_of_mem_nonComposableWords {w} hw := by
    have hK := transfer_reducedTensorWordsHomotopy_mem 𝒞 e c hc (Or.inl rfl) hw
    have hKXK := transfer_reducedTensorWordsHomotopy_mem 𝒞 e c hc (Or.inl rfl)
      (transfer_perturbationSeries_mem 𝒞 e c hh hincl hproj hc (Or.inl rfl) hK)
    rw [AInfinityAlgebra.taylor_transferHomotopy, LinearMap.comp_apply, LinearMap.sub_apply]
    exact isWordPathCompatible_letter.eq_zero_of_mem_nonComposableWords
      (Submodule.sub_mem _ hK hKXK)

private theorem comp_ofAInfinityHom_eq
    {ℬ : TauCeti.AInfinityCategory R C} {𝒟 : TauCeti.AInfinityCategory R D}
    {F : C → D} {G : D → C} (hF : Function.Injective F) (hG : Function.Injective G)
    (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒟.toAInfinityAlgebra)
    (hf : IsWordPathCompatible F f.taylor)
    (g : AInfinityHom 𝒟.toAInfinityAlgebra ℬ.toAInfinityAlgebra)
    (hg : IsWordPathCompatible G g.taylor) :
    (TauCeti.AInfinityFunctor.ofAInfinityHom g hG hg).comp
        (TauCeti.AInfinityFunctor.ofAInfinityHom f hF hf) =
      TauCeti.AInfinityFunctor.ofAInfinityHom (g.comp f) (hG.comp hF)
        (by
          rw [AInfinityHom.taylor_comp, f.barMap_eq_coalgHom]
          exact hg.comp_coalgHom hf hF) := by
  let ℱ := TauCeti.AInfinityFunctor.ofAInfinityHom f hF hf
  let 𝒢 := TauCeti.AInfinityFunctor.ofAInfinityHom g hG hg
  have hcomp_compat : IsWordPathCompatible (G ∘ F) (g.comp f).taylor := by
    rw [AInfinityHom.taylor_comp, f.barMap_eq_coalgHom]
    exact hg.comp_coalgHom hf hF
  have hinj_GF : Function.Injective (𝒢.comp ℱ).obj := hG.comp hF
  refine TauCeti.AInfinityFunctor.ext rfl (heq_of_eq (AInfinityHom.eq_liftInduced (g.comp f)
    hinj_GF hcomp_compat ((𝒢.comp ℱ).toAInfinityHom) ?_))
  refine AInfinityHom.ext <| linearMap_ext_composableWords (fun X Y w hw ↦ ?_) (fun w hw ↦ ?_)
  · rw [AInfinityStrictHom.taylor_toAInfinityHom_comp (ℬ.inducedInclusion hinj_GF),
      TauCeti.AInfinityCategory.inducedInclusion_toLinearMap, LinearMap.comp_apply]
    change totalHomMap R (𝒢.obj ∘ ℱ.obj)
        (((𝒢.inducedHom ℱ.obj).comp ℱ.toAInfinityHom).taylor w) =
      (g.comp f).taylor w
    rw [AInfinityHom.taylor_comp, LinearMap.comp_apply,
      TauCeti.AInfinityFunctor.Homotopy.totalHomMap_inducedHom_taylor 𝒢 ℱ.obj
        (ℱ.toAInfinityHom.barMap_eq_coalgHom ▸
          ℱ.isWordPathCompatible_taylor.coalgHom_mem_composableWords hw)]
    have hmap_bar : ReducedTensorWords.map (R := R) (totalHomMap R F) (ℱ.toAInfinityHom.barMap w) =
        f.barMap w := by
      change ReducedTensorWords.map (R := R) (totalHomMap R F)
          ((f.liftInduced hF hf).barMap w) = f.barMap w
      rw [(f.liftInduced hF hf).barMap_eq_coalgHom, f.barMap_eq_coalgHom,
        ← LinearMap.comp_apply (ReducedTensorWords.map (R := R) _), map_comp_coalgHom,
        f.totalHomMap_comp_taylor_liftInduced hF hf]
    have hG_lift : totalHomMap R G ∘ₗ 𝒢.toAInfinityHom.taylor = g.taylor :=
      g.totalHomMap_comp_taylor_liftInduced hG hg
    change (totalHomMap R G ∘ₗ 𝒢.toAInfinityHom.taylor)
        (ReducedTensorWords.map (R := R) (totalHomMap R F) (ℱ.toAInfinityHom.barMap w)) =
      (g.comp f).taylor w
    rw [hG_lift, hmap_bar, AInfinityHom.taylor_comp, LinearMap.comp_apply]
  · rw [AInfinityStrictHom.taylor_toAInfinityHom_comp (ℬ.inducedInclusion hinj_GF),
      TauCeti.AInfinityCategory.inducedInclusion_toLinearMap, LinearMap.comp_apply,
      (𝒢.comp ℱ).isWordPathCompatible_taylor.eq_zero_of_mem_nonComposableWords hw, map_zero,
      hcomp_compat.eq_zero_of_mem_nonComposableWords hw]

private theorem totalHomMap_comp_strict_id_totalHom (ℬ : TauCeti.AInfinityCategory R C) :
    totalHomMap R (AInfinityStrictFunctor.id ℬ).obj ∘ₗ
      (AInfinityStrictFunctor.id ℬ).totalHom.toLinearMap = LinearMap.id :=
  totalHom_linearMap_ext fun X Y u ↦ by
    rw [LinearMap.comp_apply, AInfinityStrictHom.coe_toLinearMap,
      AInfinityStrictFunctor.totalHom_homInclusion, totalHomMap_homInclusion, LinearMap.id_apply]
    rfl

private theorem inducedInclusion_comp_id_toAInfinityHom (ℬ : TauCeti.AInfinityCategory R C)
    (hinj : Function.Injective (TauCeti.AInfinityFunctor.id ℬ).obj) :
    AInfinityHom.comp (AInfinityStrictHom.toAInfinityHom (ℬ.inducedInclusion hinj))
      (TauCeti.AInfinityFunctor.id ℬ).toAInfinityHom =
      AInfinityHom.id ℬ.toAInfinityAlgebra := by
  have hinj' : Function.Injective (AInfinityStrictFunctor.id ℬ).obj := hinj
  change (ℬ.inducedInclusion hinj').toAInfinityHom.comp
    (AInfinityStrictFunctor.id ℬ).totalHom.toAInfinityHom = _
  rw [← AInfinityStrictHom.toAInfinityHom_comp, ← AInfinityStrictHom.toAInfinityHom_id]
  exact congrArg AInfinityStrictHom.toAInfinityHom <| AInfinityStrictHom.toLinearMap_injective <| by
    rw [AInfinityStrictHom.comp_toLinearMap,
      TauCeti.AInfinityCategory.inducedInclusion_toLinearMap, AInfinityStrictHom.id_toLinearMap]
    exact totalHomMap_comp_strict_id_totalHom ℬ

private theorem ofAInfinityHom_id_eq (ℬ : TauCeti.AInfinityCategory R C) :
    TauCeti.AInfinityFunctor.ofAInfinityHom (AInfinityHom.id ℬ.toAInfinityAlgebra)
        Function.injective_id
        (by rw [AInfinityHom.taylor_id]; exact isWordPathCompatible_letter) =
      TauCeti.AInfinityFunctor.id ℬ :=
  TauCeti.AInfinityFunctor.ext rfl <| heq_of_eq <|
    (AInfinityHom.eq_liftInduced _ Function.injective_id _
      (TauCeti.AInfinityFunctor.id ℬ).toAInfinityHom
      (inducedInclusion_comp_id_toAInfinityHom ℬ Function.injective_id)).symm

private theorem ofAInfinityHom_congr
    {ℬ : TauCeti.AInfinityCategory R C} {𝒟 : TauCeti.AInfinityCategory R D}
    {F₁ F₂ : C → D} {hF₁ : Function.Injective F₁} {hF₂ : Function.Injective F₂}
    {f₁ f₂ : AInfinityHom ℬ.toAInfinityAlgebra 𝒟.toAInfinityAlgebra}
    {hf₁ : IsWordPathCompatible F₁ f₁.taylor} {hf₂ : IsWordPathCompatible F₂ f₂.taylor}
    (hF : F₁ = F₂) (hf : f₁ = f₂) :
    TauCeti.AInfinityFunctor.ofAInfinityHom f₁ hF₁ hf₁ =
      TauCeti.AInfinityFunctor.ofAInfinityHom f₂ hF₂ hf₂ := by
  subst hF hf
  rfl

/-- **Categorical homological perturbation strict retraction**: the projection functor is a strict
left inverse to the extending functor, `𝒫 ∘ ℐ = id`. -/
@[scoped simp, scoped grind =]
theorem transferProjection_comp_transferInclusion :
    (𝒞.transferProjection e c hh hincl hproj hc).comp
        (𝒞.transferInclusion e c hh hincl hproj hc) =
      TauCeti.AInfinityFunctor.id (𝒞.transfer e c hh hincl hproj hc) := by
  let 𝒟 := 𝒞.transfer e c hh hincl hproj hc
  let i' : AInfinityHom 𝒟.toAInfinityAlgebra 𝒞.toAInfinityAlgebra :=
    𝒞.toAInfinityAlgebra.transferInclusion c hh hincl hproj
  let p' : AInfinityHom 𝒞.toAInfinityAlgebra 𝒟.toAInfinityAlgebra :=
    𝒞.toAInfinityAlgebra.transferProjection c hh hincl hproj
  have hcomp := comp_ofAInfinityHom_eq (ℬ := 𝒟) (𝒟 := 𝒞) e.injective e.symm.injective
    i' (𝒞.isWordPathCompatible_taylor_transferInclusion e c hh hincl hproj hc)
    p' (𝒞.isWordPathCompatible_taylor_transferProjection e c hh hincl hproj hc)
  rw [← TauCeti.AInfinityCategory.transferInclusion_def,
    ← TauCeti.AInfinityCategory.transferProjection_def] at hcomp
  rw [hcomp]
  exact (ofAInfinityHom_congr (funext e.symm_apply_apply)
    (𝒞.toAInfinityAlgebra.transferProjection_comp_transferInclusion c hh hincl hproj)).trans
      (ofAInfinityHom_id_eq 𝒟)

/-- Equality of object maps between `id_𝒞` and `ℐ ∘ 𝒫`. -/
theorem id_obj_eq_transferInclusion_comp_transferProjection_obj :
    (TauCeti.AInfinityFunctor.id 𝒞).obj =
      ((𝒞.transferInclusion e c hh hincl hproj hc).comp
        (𝒞.transferProjection e c hh hincl hproj hc)).obj := by
  funext U
  simp only [TauCeti.AInfinityFunctor.id_obj, TauCeti.AInfinityFunctor.comp_obj,
    TauCeti.AInfinityCategory.transferInclusion_obj,
    TauCeti.AInfinityCategory.transferProjection_obj, e.apply_symm_apply]

private theorem toTargetHom_id_transferInclusion_comp_transferProjection :
    (TauCeti.AInfinityFunctor.id 𝒞).toTargetHom
        (id_obj_eq_transferInclusion_comp_transferProjection_obj 𝒞 e c hh hincl hproj hc) =
      (TauCeti.AInfinityFunctor.id 𝒞).toAInfinityHom.comp
        ((𝒞.toAInfinityAlgebra.transferInclusion c hh hincl hproj).comp
          (𝒞.toAInfinityAlgebra.transferProjection c hh hincl hproj)) := by
  let 𝒟 := 𝒞.transfer e c hh hincl hproj hc
  let i' : AInfinityHom 𝒟.toAInfinityAlgebra 𝒞.toAInfinityAlgebra :=
    𝒞.toAInfinityAlgebra.transferInclusion c hh hincl hproj
  let p' : AInfinityHom 𝒞.toAInfinityAlgebra 𝒟.toAInfinityAlgebra :=
    𝒞.toAInfinityAlgebra.transferProjection c hh hincl hproj
  have hcomp_eq := comp_ofAInfinityHom_eq (ℬ := 𝒞) (𝒟 := 𝒟)
    e.symm.injective e.injective p'
    (𝒞.isWordPathCompatible_taylor_transferProjection e c hh hincl hproj hc) i'
    (𝒞.isWordPathCompatible_taylor_transferInclusion e c hh hincl hproj hc)
  rw [← TauCeti.AInfinityCategory.transferProjection_def,
    ← TauCeti.AInfinityCategory.transferInclusion_def] at hcomp_eq
  let 𝒥 := (𝒞.transferInclusion e c hh hincl hproj hc).comp
    (𝒞.transferProjection e c hh hincl hproj hc)
  have hobj_sym : (⇑e ∘ ⇑e.symm : C → C) = (TauCeti.AInfinityFunctor.id 𝒞).obj :=
    funext e.apply_symm_apply
  have hcompat_id : IsWordPathCompatible (TauCeti.AInfinityFunctor.id 𝒞).obj
      (i'.comp p').taylor := by
    have h := (𝒞.isWordPathCompatible_taylor_transferInclusion e c hh hincl hproj hc).comp_coalgHom
      (𝒞.isWordPathCompatible_taylor_transferProjection e c hh hincl hproj hc) e.symm.injective
    rw [hobj_sym] at h
    rw [AInfinityHom.taylor_comp, p'.barMap_eq_coalgHom]
    exact h
  have hinj_id : Function.Injective (TauCeti.AInfinityFunctor.id 𝒞).obj := Function.injective_id
  have htarget_eq : (TauCeti.AInfinityFunctor.id 𝒞).toTargetHom
        (id_obj_eq_transferInclusion_comp_transferProjection_obj 𝒞 e c hh hincl hproj hc) =
      (i'.comp p').liftInduced hinj_id hcompat_id := by
    refine AInfinityHom.eq_liftInduced (i'.comp p') hinj_id hcompat_id _ ?_
    have key : ∀ (𝒢 : TauCeti.AInfinityFunctor 𝒞 𝒞)
        (hG : (TauCeti.AInfinityFunctor.id 𝒞).obj = 𝒢.obj),
        (𝒞.inducedInclusion hinj_id).toAInfinityHom.comp
          ((TauCeti.AInfinityFunctor.id 𝒞).toTargetHom (𝒢 := 𝒢) hG) =
        (𝒞.inducedInclusion (hG ▸ hinj_id)).toAInfinityHom.comp 𝒢.toAInfinityHom := by
      rintro ⟨G, g, hg⟩ hG
      dsimp only at hG
      subst G
      rfl
    rw [key 𝒥 (id_obj_eq_transferInclusion_comp_transferProjection_obj 𝒞 e c hh hincl hproj hc)]
    have key₂ : ∀ (𝒢₁ 𝒢₂ : TauCeti.AInfinityFunctor 𝒞 𝒞) (h₁₂ : 𝒢₁ = 𝒢₂)
        (hinj : Function.Injective 𝒢₁.obj),
        (𝒞.inducedInclusion hinj).toAInfinityHom.comp 𝒢₁.toAInfinityHom =
          (𝒞.inducedInclusion (h₁₂ ▸ hinj)).toAInfinityHom.comp 𝒢₂.toAInfinityHom := by
      rintro _ _ rfl _
      rfl
    rw [key₂ 𝒥 _ hcomp_eq, TauCeti.AInfinityFunctor.ofAInfinityHom_toAInfinityHom]
    exact AInfinityHom.inducedInclusion_comp_liftInduced (i'.comp p') _ _
  rw [htarget_eq]
  refine (AInfinityHom.eq_liftInduced (i'.comp p') hinj_id hcompat_id _ ?_).symm
  rw [← AInfinityHom.comp_assoc, inducedInclusion_comp_id_toAInfinityHom 𝒞 hinj_id,
    AInfinityHom.id_comp]
  rfl

private noncomputable def castHomHomotopy {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {AA : AInfinityAlgebra R M} {BB : AInfinityAlgebra R N}
    {f f' g g' : AInfinityHom AA BB} (hf : f = f') (hg : g = g')
    (H : AInfinityHom.Homotopy f g) : AInfinityHom.Homotopy f' g' :=
  hf ▸ hg ▸ H

private theorem taylor_castHomHomotopy {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {AA : AInfinityAlgebra R M} {BB : AInfinityAlgebra R N}
    {f f' g g' : AInfinityHom AA BB} (hf : f = f') (hg : g = g')
    (H : AInfinityHom.Homotopy f g) :
    (castHomHomotopy hf hg H).taylor = H.taylor := by
  subst hf hg
  rfl

private theorem taylor_id_comp_barHomotopy_apply {ℬ : TauCeti.AInfinityCategory R C}
    {f g : AInfinityHom ℬ.toAInfinityAlgebra ℬ.toAInfinityAlgebra}
    (H : AInfinityHom.Homotopy f g) (w : ReducedTensorWords R (TotalHom R C)) :
    (TauCeti.AInfinityFunctor.id ℬ).toAInfinityHom.taylor (H.barHomotopy w) =
      (AInfinityStrictFunctor.id ℬ).totalHom (H.taylor w) := by
  change (AInfinityStrictFunctor.id ℬ).totalHom.toAInfinityHom.taylor (H.barHomotopy w) = _
  rw [AInfinityStrictHom.taylor_toAInfinityHom, LinearMap.comp_apply,
    ← LinearMap.comp_apply (letter R _), ← AInfinityHom.Homotopy.taylor_def]
  rfl

/-- **Categorical homological perturbation homotopy**: the perturbed tensor-trick homotopy
`K - K X K` upgrades to a path-compatible `A∞` functor homotopy
`ℋ_tr : id_𝒞 ⇒ transferInclusion ∘ transferProjection`. -/
noncomputable def transferFunctorHomotopy :
    (TauCeti.AInfinityFunctor.id 𝒞).Homotopy
      (id_obj_eq_transferInclusion_comp_transferProjection_obj 𝒞 e c hh hincl hproj hc) := by
  let H₀ := 𝒞.toAInfinityAlgebra.transferHomotopy c hh hincl hproj
  let σ := (TauCeti.AInfinityFunctor.id 𝒞).toAInfinityHom
  have hsrc : σ.comp (AInfinityHom.id 𝒞.toAInfinityAlgebra) = σ := σ.comp_id
  have hdst : σ.comp ((𝒞.toAInfinityAlgebra.transferInclusion c hh hincl hproj).comp
      (𝒞.toAInfinityAlgebra.transferProjection c hh hincl hproj)) =
      (TauCeti.AInfinityFunctor.id 𝒞).toTargetHom
        (id_obj_eq_transferInclusion_comp_transferProjection_obj 𝒞 e c hh hincl hproj hc) :=
    (toTargetHom_id_transferInclusion_comp_transferProjection 𝒞 e c hh hincl hproj hc).symm
  refine ⟨castHomHomotopy hsrc hdst (H₀.compRight σ), ?_⟩
  rw [taylor_castHomHomotopy, AInfinityHom.Homotopy.taylor_compRight]
  have hH₀ := isWordPathCompatible_taylor_transferHomotopy 𝒞 e c hh hincl hproj hc
  exact {
    mem_range_of_mem_composableWords := fun {U V} {w} hw ↦ by
      obtain ⟨f, hf⟩ := hH₀.mem_range_of_mem_composableWords hw
      rw [LinearMap.comp_apply, taylor_id_comp_barHomotopy_apply, ← hf,
        AInfinityStrictFunctor.totalHom_homInclusion]
      exact LinearMap.mem_range_self _ _
    eq_zero_of_mem_nonComposableWords := fun {w} hw ↦ by
      rw [LinearMap.comp_apply, taylor_id_comp_barHomotopy_apply,
        hH₀.eq_zero_of_mem_nonComposableWords hw]
      exact map_zero _ }

/-- On each Hom module `Hom_𝒞(U, V)`, the unary component of `transferFunctorHomotopy` coincides
with the restriction of the contraction homotopy `c.homotopy`. -/
@[simp, grind =]
theorem homInclusion_homComponent_transferFunctorHomotopy (U V : C)
    (f : homModule (R := R) U V) :
    homInclusion U V
        ((transferFunctorHomotopy 𝒞 e c hh hincl hproj hc).homComponent U V f) =
      c.homotopy (homInclusion U V f) := by
  have hinc := congrArg (totalHomMap R (TauCeti.AInfinityFunctor.id 𝒞).obj)
    ((transferFunctorHomotopy 𝒞 e c hh hincl hproj hc).homInclusion_homComponent U V f)
  rw [totalHomMap_homInclusion, AInfinityHom.Homotopy.linearHomotopy_apply] at hinc
  refine hinc.trans ?_
  let H₀ := 𝒞.toAInfinityAlgebra.transferHomotopy c hh hincl hproj
  have htaylor : (transferFunctorHomotopy 𝒞 e c hh hincl hproj hc).1.taylor =
      (TauCeti.AInfinityFunctor.id 𝒞).toAInfinityHom.taylor ∘ₗ H₀.barHomotopy :=
    (taylor_castHomHomotopy _ _ _).trans (AInfinityHom.Homotopy.taylor_compRight H₀ _)
  rw [htaylor, LinearMap.comp_apply, taylor_id_comp_barHomotopy_apply]
  change (totalHomMap R (AInfinityStrictFunctor.id 𝒞).obj ∘ₗ
      (AInfinityStrictFunctor.id 𝒞).totalHom.toLinearMap) (H₀.taylor _) = _
  rw [totalHomMap_comp_strict_id_totalHom 𝒞, LinearMap.id_apply,
    ← AInfinityHom.Homotopy.linearHomotopy_apply, AInfinityAlgebra.linearHomotopy_transferHomotopy]

end GeneralContraction

section MinimalModel

variable {K : Type w} [Field K] [GradedLinearQuiver.{u₁, v₁, w} K C]
  (𝒞 : TauCeti.AInfinityCategory K C)

private theorem minimalModel_retraction_and_comp :
    𝒞.minimalModelProjection.comp 𝒞.minimalModelInclusion =
        TauCeti.AInfinityFunctor.id 𝒞.minimalModel ∧
      𝒞.minimalModelInclusion.comp 𝒞.minimalModelProjection =
        (𝒞.transferInclusion 𝒞.cohomologyQuiverEquiv 𝒞.cohomologyContraction
          𝒞.isHomogeneous_cohomologyContraction_homotopy
          𝒞.isHomogeneous_cohomologyContraction_incl
          𝒞.isHomogeneous_cohomologyContraction_proj
          𝒞.isHomCompatible_cohomologyContraction).comp
        (𝒞.transferProjection 𝒞.cohomologyQuiverEquiv 𝒞.cohomologyContraction
          𝒞.isHomogeneous_cohomologyContraction_homotopy
          𝒞.isHomogeneous_cohomologyContraction_incl
          𝒞.isHomogeneous_cohomologyContraction_proj
          𝒞.isHomCompatible_cohomologyContraction) := by
  let 𝒟 := 𝒞.transfer 𝒞.cohomologyQuiverEquiv 𝒞.cohomologyContraction
    𝒞.isHomogeneous_cohomologyContraction_homotopy 𝒞.isHomogeneous_cohomologyContraction_incl
    𝒞.isHomogeneous_cohomologyContraction_proj 𝒞.isHomCompatible_cohomologyContraction
  have helper : ∀ (ℳ : TauCeti.AInfinityCategory K 𝒞.CohomologyQuiver) (h : ℳ = 𝒟)
      (I : TauCeti.AInfinityFunctor ℳ 𝒞) (P : TauCeti.AInfinityFunctor 𝒞 ℳ),
      ((h ▸ P).comp (h ▸ I) = TauCeti.AInfinityFunctor.id 𝒟 →
        P.comp I = TauCeti.AInfinityFunctor.id ℳ) ∧
      (h ▸ I).comp (h ▸ P) = I.comp P := by
    rintro _ rfl _ _
    exact ⟨id, rfl⟩
  obtain ⟨hPI, hIP⟩ := helper 𝒞.minimalModel 𝒞.minimalModel_def
    𝒞.minimalModelInclusion 𝒞.minimalModelProjection
  rw [𝒞.minimalModelInclusion_def, 𝒞.minimalModelProjection_def] at hPI hIP
  exact ⟨hPI (transferProjection_comp_transferInclusion 𝒞 _ _ _ _ _ _), hIP.symm⟩

/-- **Minimal-model strict retraction**: over a field, the projection onto the minimal model is a
strict left inverse to the minimal-model inclusion, `𝒫_min ∘ ℐ_min = id_ℳ(𝒞)`. -/
@[scoped simp, scoped grind =]
theorem minimalModelProjection_comp_minimalModelInclusion :
    𝒞.minimalModelProjection.comp 𝒞.minimalModelInclusion =
      TauCeti.AInfinityFunctor.id 𝒞.minimalModel :=
  (minimalModel_retraction_and_comp 𝒞).1

/-- Equality of object maps between `id_𝒞` and `minimalModelInclusion ∘ minimalModelProjection`. -/
theorem id_obj_eq_minimalModelInclusion_comp_minimalModelProjection_obj :
    (TauCeti.AInfinityFunctor.id 𝒞).obj =
      (𝒞.minimalModelInclusion.comp 𝒞.minimalModelProjection).obj := by
  funext U
  simp only [TauCeti.AInfinityFunctor.id_obj, TauCeti.AInfinityFunctor.comp_obj,
    TauCeti.AInfinityCategory.minimalModelInclusion_obj,
    TauCeti.AInfinityCategory.minimalModelProjection_obj]

private noncomputable def transportHomotopyTarget {ℱ 𝒢₁ 𝒢₂ : TauCeti.AInfinityFunctor 𝒞 𝒞}
    (hG : 𝒢₁ = 𝒢₂) {h₁ : ℱ.obj = 𝒢₁.obj} {h₂ : ℱ.obj = 𝒢₂.obj}
    (H : ℱ.Homotopy h₁) : ℱ.Homotopy h₂ := by
  subst hG
  exact H

private theorem homComponent_transportHomotopyTarget {ℱ 𝒢₁ 𝒢₂ : TauCeti.AInfinityFunctor 𝒞 𝒞}
    (hG : 𝒢₁ = 𝒢₂) {h₁ : ℱ.obj = 𝒢₁.obj} {h₂ : ℱ.obj = 𝒢₂.obj}
    (H : ℱ.Homotopy h₁) (U V : C) :
    (transportHomotopyTarget 𝒞 hG (h₂ := h₂) H).homComponent U V = H.homComponent U V := by
  subst hG
  rfl

/-- **Minimal-model functor homotopy**: over a field, the identity functor of `𝒞` is canonically
homotopic to `minimalModelInclusion ∘ minimalModelProjection`. -/
noncomputable def minimalModelFunctorHomotopy :
    (TauCeti.AInfinityFunctor.id 𝒞).Homotopy
      (id_obj_eq_minimalModelInclusion_comp_minimalModelProjection_obj 𝒞) :=
  transportHomotopyTarget 𝒞 (minimalModel_retraction_and_comp 𝒞).2.symm
    (transferFunctorHomotopy 𝒞 𝒞.cohomologyQuiverEquiv 𝒞.cohomologyContraction
      𝒞.isHomogeneous_cohomologyContraction_homotopy 𝒞.isHomogeneous_cohomologyContraction_incl
      𝒞.isHomogeneous_cohomologyContraction_proj 𝒞.isHomCompatible_cohomologyContraction)

/-- On each Hom module `Hom_𝒞(U, V)`, the unary component of `minimalModelFunctorHomotopy` is the
chosen cohomology contraction homotopy. -/
@[simp, grind =]
theorem homComponent_minimalModelFunctorHomotopy (U V : C) (f : homModule (R := K) U V) :
    (minimalModelFunctorHomotopy 𝒞).homComponent U V f =
      (𝒞.homAlgebra U V).cohomologyContraction.homotopy f := by
  apply homInclusion_injective U V
  rw [minimalModelFunctorHomotopy, homComponent_transportHomotopyTarget]
  exact (homInclusion_homComponent_transferFunctorHomotopy 𝒞 𝒞.cohomologyQuiverEquiv
    𝒞.cohomologyContraction 𝒞.isHomogeneous_cohomologyContraction_homotopy
    𝒞.isHomogeneous_cohomologyContraction_incl 𝒞.isHomogeneous_cohomologyContraction_proj
    𝒞.isHomCompatible_cohomologyContraction U V f).trans
      (𝒞.cohomologyContraction_homotopy_homInclusion U V f)

end MinimalModel

end TransferHomotopy

end AInfinityCategory

/-! ### Non-vacuity witness: distinct homotopic `A∞` functors over any nontrivial ring -/

namespace AInfinityFunctor

section NontrivialWitness

open GradedLinearQuiver

universe w

variable (R : Type w) [CommRing R]

private def contractibleHomotopyMap : (R × R) →ₗ[R] (R × R) :=
  (LinearMap.inl R R R).comp (LinearMap.snd R R R)

private theorem contractibleHomotopy_homInclusion (u : R × R) :
    let 𝒜 := AInfinityAlgebra.acyclicTwoTerm R
    let pt := AInfinitySingleObj.star 𝒜
    let ev := AInfinitySingleObj.totalHomEquiv 𝒜
    ev (contractibleHomotopyMap R (ev.symm (homInclusion pt pt u))) =
      homInclusion pt pt (contractibleHomotopyMap R u) := by
  dsimp only
  rw [AInfinitySingleObj.totalHomEquiv_symm_apply, homProjection_homInclusion,
    AInfinitySingleObj.totalHomEquiv_apply]

private noncomputable def contractibleZeroAlgebra : AInfinityAlgebra R PUnit.{w + 1} :=
  AInfinityAlgebra.ofStasheff (InternalGrading.ofDecomposition (trivialGrading R _)) (fun _ ↦ 0) rfl
    (fun _ _ ↦ MultilinearMap.isHomogeneous_def.2 fun _ _ _ ↦ zero_mem _) 0
    ((AInfinity.isSuspension_def _ _ _).2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)

private noncomputable def contractibleContraction :
    LinearSpecialContraction
      (AInfinitySingleObj.aInfinityCategory (AInfinityAlgebra.acyclicTwoTerm R)).differential
      (0 : Module.End R (TotalHom R (AInfinitySingleObj (contractibleZeroAlgebra R)))) where
  incl := 0
  proj := 0
  homotopy := (AInfinitySingleObj.totalHomEquiv (AInfinityAlgebra.acyclicTwoTerm R)).toLinearMap ∘ₗ
    contractibleHomotopyMap R ∘ₗ
    (AInfinitySingleObj.totalHomEquiv (AInfinityAlgebra.acyclicTwoTerm R)).symm.toLinearMap
  dM_comp_incl := by ext; simp
  proj_comp_dM := by ext; simp
  proj_comp_incl := totalHom_linearMap_ext fun _ _ f ↦ by
    have hf0 : f = 0 := Subsingleton.elim (α := PUnit.{w + 1}) f 0
    rw [LinearMap.comp_apply, LinearMap.id_apply, hf0, map_zero, map_zero, map_zero]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    let 𝒜 := AInfinityAlgebra.acyclicTwoTerm R
    let pt := AInfinitySingleObj.star 𝒜
    let ev := AInfinitySingleObj.totalHomEquiv 𝒜
    refine totalHom_linearMap_ext fun X Y f ↦ ?_
    obtain rfl := Subsingleton.elim X pt
    obtain rfl := Subsingleton.elim Y pt
    have hd (u : R × R) : (AInfinitySingleObj.aInfinityCategory 𝒜).differential
        (homInclusion pt pt u) =
          homInclusion pt pt (AInfinityAlgebra.acyclicTwoTermDiff R u) := by
      rw [← TauCeti.AInfinityCategory.homInclusion_homDifferential,
        AInfinitySingleObj.homDifferential_aInfinityCategory,
        AInfinityAlgebra.acyclicTwoTerm_m_one, AInfinityAlgebra.acyclicTwoTermDiff_apply]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.zero_apply, map_zero, sub_zero, LinearEquiv.coe_coe]
    change (AInfinitySingleObj.aInfinityCategory 𝒜).differential
        (ev (contractibleHomotopyMap R (ev.symm (homInclusion pt pt f)))) +
      ev (contractibleHomotopyMap R
        (ev.symm ((AInfinitySingleObj.aInfinityCategory 𝒜).differential (homInclusion pt pt f)))) =
      homInclusion pt pt f
    rw [contractibleHomotopy_homInclusion R, hd, hd, contractibleHomotopy_homInclusion R, ← map_add,
      AInfinityAlgebra.acyclicTwoTermDiff_apply, AInfinityAlgebra.acyclicTwoTermDiff_apply]
    exact congrArg (homInclusion pt pt) (Prod.ext (zero_add f.1) (add_zero f.2))
  homotopy_comp_incl := by ext; simp
  proj_comp_homotopy := by ext; simp
  homotopy_comp_homotopy := by
    let 𝒜 := AInfinityAlgebra.acyclicTwoTerm R
    let pt := AInfinitySingleObj.star 𝒜
    let ev := AInfinitySingleObj.totalHomEquiv 𝒜
    refine totalHom_linearMap_ext fun X Y f ↦ ?_
    obtain rfl := Subsingleton.elim X pt
    obtain rfl := Subsingleton.elim Y pt
    change ev (contractibleHomotopyMap R (ev.symm
        (ev (contractibleHomotopyMap R (ev.symm (homInclusion pt pt f)))))) = 0
    rw [ev.symm_apply_apply, AInfinitySingleObj.totalHomEquiv_symm_apply,
      homProjection_homInclusion]
    have hsq : contractibleHomotopyMap R (contractibleHomotopyMap R f) = 0 := rfl
    rw [hsq, map_zero]

/-- Over any nontrivial commutative ring `R`, there exist an `A∞` category `𝒞` and two distinct
parallel `A∞` functors `ℱ ≠ 𝒢 : 𝒞 ⟶ 𝒞` with identical object map connected by a path-compatible
`A∞` functor homotopy. -/
theorem exists_ne_and_nonempty_homotopy [Nontrivial R] :
    ∃ (C : Type) (_ : GradedLinearQuiver.{0, w, w} R C) (𝒞 : TauCeti.AInfinityCategory R C)
      (ℱ 𝒢 : TauCeti.AInfinityFunctor 𝒞 𝒞) (hobj : ℱ.obj = 𝒢.obj),
      ℱ ≠ 𝒢 ∧ Nonempty (ℱ.Homotopy hobj) := by
  let 𝒜 := AInfinityAlgebra.acyclicTwoTerm R
  let pt := AInfinitySingleObj.star 𝒜
  let 𝒞 := AInfinitySingleObj.aInfinityCategory 𝒜
  let 𝒜₀ := contractibleZeroAlgebra R
  let D := AInfinitySingleObj 𝒜₀
  let e : D ≃ AInfinitySingleObj 𝒜 :=
    { toFun := fun _ ↦ pt
      invFun := fun _ ↦ AInfinitySingleObj.star 𝒜₀
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let c := contractibleContraction R
  have hG_eq : (grading (R := R) pt pt).piece = (AInfinityAlgebra.acyclicTwoTermGrading R).piece :=
    congrArg InternalGrading.piece (AInfinityAlgebra.acyclicTwoTerm_grading R)
  have hh : LinearMap.IsHomogeneous c.homotopy 𝒞.grading.piece 𝒞.grading.piece (-1) := by
    rw [LinearMap.isHomogeneous_def, 𝒞.grading_eq]
    intro p x hx
    refine totalGrading_piece_induction (P := fun x ↦ c.homotopy x ∈ _) (by simp)
      (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) (fun X Y f hf ↦ ?_) hx
    obtain rfl := Subsingleton.elim X pt
    obtain rfl := Subsingleton.elim Y pt
    have hf' : (f : R × R) ∈ (AInfinityAlgebra.acyclicTwoTermGrading R).piece p := hG_eq ▸ hf
    have hmap : contractibleHomotopyMap R f ∈
        (AInfinityAlgebra.acyclicTwoTermGrading R).piece (p + -1) := by
      rw [AInfinityAlgebra.mem_acyclicTwoTermGrading_iff] at hf' ⊢
      rcases hf'.2 with rfl | hf2
      · exact ⟨Or.inl (by omega), Or.inr rfl⟩
      · exact ⟨Or.inr (by simp [contractibleHomotopyMap, hf2]), Or.inr rfl⟩
    change (AInfinitySingleObj.totalHomEquiv 𝒜)
        (contractibleHomotopyMap R ((AInfinitySingleObj.totalHomEquiv 𝒜).symm
          (homInclusion pt pt f))) ∈ _
    rw [contractibleHomotopy_homInclusion R, homInclusion_mem_totalGrading_piece_iff, hG_eq]
    exact hmap
  have hincl : LinearMap.IsHomogeneous c.incl (totalGrading R D).piece 𝒞.grading.piece 0 :=
    LinearMap.isHomogeneous_def.2 fun _ _ _ ↦ zero_mem _
  have hproj : LinearMap.IsHomogeneous c.proj 𝒞.grading.piece (totalGrading R D).piece 0 :=
    LinearMap.isHomogeneous_def.2 fun _ _ _ ↦ zero_mem _
  have hc : c.IsHomCompatible e :=
    { incl_homInclusion_mem := fun _ _ _ ↦ zero_mem _
      proj_homInclusion_mem := fun _ _ _ ↦ zero_mem _
      homotopy_homInclusion_mem := fun U V u ↦ by
        obtain rfl := Subsingleton.elim U pt
        obtain rfl := Subsingleton.elim V pt
        exact ⟨contractibleHomotopyMap R u, (contractibleHomotopy_homInclusion R u).symm⟩ }
  let ℱ := TauCeti.AInfinityFunctor.id 𝒞
  let 𝒢 := (𝒞.transferInclusion e c hh hincl hproj hc).comp
    (𝒞.transferProjection e c hh hincl hproj hc)
  refine ⟨AInfinitySingleObj 𝒜, inferInstance, 𝒞, ℱ, 𝒢,
    AInfinityCategory.id_obj_eq_transferInclusion_comp_transferProjection_obj
      𝒞 e c hh hincl hproj hc, ?_,
    ⟨AInfinityCategory.transferFunctorHomotopy 𝒞 e c hh hincl hproj hc⟩⟩
  intro hFG
  have h1 : ℱ.map pt pt ((1 : R), (0 : R)) = ((1 : R), (0 : R)) :=
    TauCeti.AInfinityFunctor.id_map_apply 𝒞 _
  have h2 : 𝒢.map pt pt ((1 : R), (0 : R)) = 0 := by
    apply homInclusion_injective (𝒢.obj pt) (𝒢.obj pt)
    rw [map_zero, TauCeti.AInfinityFunctor.comp_map_apply]
    have hI := 𝒞.homInclusion_map_transferInclusion e c hh hincl hproj hc
      ((𝒞.transferProjection e c hh hincl hproj hc).obj pt)
      ((𝒞.transferProjection e c hh hincl hproj hc).obj pt)
      ((𝒞.transferProjection e c hh hincl hproj hc).map pt pt ((1 : R), (0 : R)))
    exact hI.trans rfl
  have heq : ℱ.map pt pt ((1 : R), (0 : R)) = 𝒢.map pt pt ((1 : R), (0 : R)) := by
    have helper : ∀ (F₁ F₂ : TauCeti.AInfinityFunctor 𝒞 𝒞), F₁ = F₂ →
        ∀ x : homModule (R := R) pt pt,
          (F₁.map pt pt x : R × R) = (F₂.map pt pt x : R × R) := by
      rintro _ _ rfl _; rfl
    exact helper ℱ 𝒢 hFG _
  rw [h1, h2] at heq
  exact one_ne_zero (congrArg Prod.fst heq)

end NontrivialWitness

end AInfinityFunctor

end PaperLib
