/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Convenient.WeakHausdorff
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Condensed.Functors
public import Mathlib.Condensed.TopCatAdjunction
public import TauCeti.CategoryTheory.Topos.Quasicompact

import PaperLib.CategoryTheory.Sites.GiraudAxioms
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
import Mathlib.CategoryTheory.EffectiveEpi.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
import Mathlib.CategoryTheory.Sites.Coherent.LocallySurjective
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.Condensed.EffectiveEpi
import Mathlib.Condensed.Epi
import Mathlib.Condensed.Limits
import Mathlib.Topology.Category.CompHaus.EffectiveEpi
import Mathlib.Topology.Category.Profinite.EffectiveEpi
import Mathlib.Topology.Category.Stonean.EffectiveEpi
import Mathlib.Topology.Category.Stonean.Limits
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.Category.TopCat.Compact

/-!
# Quasi-Compact and Quasi-Separated Condensed Sets and Compact Hausdorff Equivalence

This module develops quasi-compact (`IsQuasiCompactCondensed`), quasi-separated
(`IsQuasiSeparatedCondensed`), and qcqs (`IsQcqsCondensed`) condensed sets in `CondensedSet.{u}`
under standard Lean axioms:

1. **Effective epimorphisms & profinite covers**: characterizes `EffectiveEpi`/`EffectiveEpiFamily`,
   proves Van Kampen universality and base-change stability, and gives profinite/CompHaus/Stonean
   cover and fiber-product criteria.
2. **Closure properties**: closure under initial/terminal objects, finite coproducts, images,
   products, and fiber products.
3. **Equivalence with `CompHaus.{u}`**: closed-equivalence-relation Hausdorff quotients and the
   equivalence `CompHaus.{u} ≌ ObjectProperty.FullSubcategory IsQcqsCondensed`.
4. **Weak Hausdorffness & sequential `T₁` exhaustions**: links `UWeakHausdorffSpace.{u}` with
   `IsQuasiSeparatedCondensed` and proves compactness-lift and `UCGWHSpace`/sheaf-colimit theorems.

## Main definitions

* `PaperLib.Condensed.ProfiniteLightQcqs.IsQuasiCompactCondensed`: quasi-compact condensed sets.
* `PaperLib.Condensed.ProfiniteLightQcqs.IsQuasiSeparatedCondensed`: quasi-separated condensed sets.
* `PaperLib.Condensed.ProfiniteLightQcqs.IsQcqsCondensed`: qcqs condensed sets.
* `PaperLib.Condensed.ProfiniteLightQcqs.compHausQuotientOfClosedRel`: compact Hausdorff quotient
  by a closed equivalence relation.
* `PaperLib.Condensed.ProfiniteLightQcqs.compHausYonedaQcqsEquivalence`: the categorical
  equivalence `CompHaus.{u} ≌ ObjectProperty.FullSubcategory IsQcqsCondensed`.

## Main results

* `PaperLib.Condensed.ProfiniteLightQcqs.isQuasiCompactCondensed_profiniteSurjection_iff`,
  `PaperLib.Condensed.ProfiniteLightQcqs.isQuasiCompactCondensed_compHausSurjection_iff`:
  characterizations of quasi-compact condensed sets by profinite and compact Hausdorff covers.
* `PaperLib.Condensed.ProfiniteLightQcqs.compactHausdorff_yonedaQcqs_equivalence`: restricted
  Yoneda yields an equivalence between `CompHaus.{u}` and qcqs condensed sets.
* `PaperLib.Condensed.ProfiniteLightQcqs.isQuasiSeparatedCondensed_topCat_iff_uWeakHausdorffSpace`:
  for compactly generated spaces, quasi-separatedness is equivalent to weak Hausdorffness.
* `PaperLib.Condensed.ProfiniteLightQcqs.sequentialClosedExhaustion_isColimit_condensed`:
  sequential closed exhaustions of `T₁` spaces commute with `topCatToCondensedSet`.

## References

* P. Scholze, *Lectures on Condensed Mathematics*, 2019, Lecture 1.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989, Chapter 3,
  `ISBN 3-88538-006-4`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology

namespace PaperLib.Condensed.ProfiniteLightQcqs

universe w v u

section CoreDefinitions

/-- `X : CondensedSet.{u}` is *quasi-compact* if every `(u + 1)`-indexed effective epimorphic
family onto `X` admits a finite effective epimorphic subfamily. -/
@[expose] def IsQuasiCompactCondensed (X : CondensedSet.{u}) : Prop :=
  TauCeti.Topos.IsQuasicompact X

/-- Definitional unfolding of `IsQuasiCompactCondensed`. -/
theorem isQuasiCompactCondensed_def (X : CondensedSet.{u}) :
    IsQuasiCompactCondensed X = TauCeti.Topos.IsQuasicompact X := rfl

/-- Characterization of `IsQuasiCompactCondensed` via `TauCeti.Topos.IsQuasicompact`. -/
@[simp, grind =] theorem isQuasiCompactCondensed_iff (X : CondensedSet.{u}) :
    IsQuasiCompactCondensed X ↔ TauCeti.Topos.IsQuasicompact X := Iff.rfl

/-- Quasi-compactness of condensed sets is invariant under isomorphism. -/
theorem isQuasiCompactCondensed_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y)
    (hX : IsQuasiCompactCondensed X) : IsQuasiCompactCondensed Y :=
  TauCeti.Topos.IsQuasicompact.of_iso e hX

/-- Isomorphic condensed sets are simultaneously quasi-compact. -/
theorem isQuasiCompactCondensed_iff_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y) :
    IsQuasiCompactCondensed X ↔ IsQuasiCompactCondensed Y :=
  TauCeti.Topos.isQuasicompact_iff_of_iso e

/-- `X : CondensedSet.{u}` is *quasi-separated* if every fiber product over `X` of two
quasi-compact condensed sets is quasi-compact. -/
@[expose] def IsQuasiSeparatedCondensed (X : CondensedSet.{u}) : Prop :=
  TauCeti.Topos.IsQuasiseparated X

/-- Definitional unfolding of `IsQuasiSeparatedCondensed`. -/
theorem isQuasiSeparatedCondensed_def (X : CondensedSet.{u}) :
    IsQuasiSeparatedCondensed X = TauCeti.Topos.IsQuasiseparated X := rfl

/-- Characterization of `IsQuasiSeparatedCondensed` via `TauCeti.Topos.IsQuasiseparated`. -/
@[simp, grind =] theorem isQuasiSeparatedCondensed_iff (X : CondensedSet.{u}) :
    IsQuasiSeparatedCondensed X ↔ TauCeti.Topos.IsQuasiseparated X := Iff.rfl

private theorem isPullback_comp_right_of_mono {A B W X Y : CondensedSet.{u}}
    {f : A ⟶ X} {g : B ⟶ X} {fst : W ⟶ A} {snd : W ⟶ B} (hp : IsPullback fst snd f g)
    (m : X ⟶ Y) [Mono m] : IsPullback fst snd (f ≫ m) (g ≫ m) :=
  IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk fst snd (by rw [← Category.assoc, ← Category.assoc, hp.w])) fun s ↦
    have hs : s.fst ≫ f = s.snd ≫ g := by
      rw [← cancel_mono m, Category.assoc, Category.assoc]; exact s.condition
    ⟨hp.lift s.fst s.snd hs, hp.lift_fst _ _ _, hp.lift_snd _ _ _, fun {k} hk₁ hk₂ ↦
      hp.hom_ext (hk₁.trans (hp.lift_fst _ _ _).symm) (hk₂.trans (hp.lift_snd _ _ _).symm)⟩)

/-- Quasi-separatedness of condensed sets is invariant under isomorphism. -/
theorem isQuasiSeparatedCondensed_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y)
    (hX : IsQuasiSeparatedCondensed X) : IsQuasiSeparatedCondensed Y := by
  rw [isQuasiSeparatedCondensed_iff, TauCeti.Topos.isQuasiseparated_iff] at hX ⊢
  intro A B W f g fst snd hp hA hB
  exact hX (f ≫ e.inv) (g ≫ e.inv) fst snd (isPullback_comp_right_of_mono hp e.inv) hA hB

/-- Isomorphic condensed sets are simultaneously quasi-separated. -/
theorem isQuasiSeparatedCondensed_iff_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y) :
    IsQuasiSeparatedCondensed X ↔ IsQuasiSeparatedCondensed Y :=
  ⟨isQuasiSeparatedCondensed_of_iso e, isQuasiSeparatedCondensed_of_iso e.symm⟩

/-- `X : CondensedSet.{u}` is *qcqs* if it is both quasi-compact and quasi-separated. -/
@[expose] def IsQcqsCondensed (X : CondensedSet.{u}) : Prop :=
  IsQuasiCompactCondensed X ∧ IsQuasiSeparatedCondensed X

/-- Definitional unfolding of `IsQcqsCondensed`. -/
theorem isQcqsCondensed_def (X : CondensedSet.{u}) :
    IsQcqsCondensed X = (IsQuasiCompactCondensed X ∧ IsQuasiSeparatedCondensed X) := rfl

/-- Characterization of `IsQcqsCondensed` as conjunction of qc and qs. -/
@[simp, grind =] theorem isQcqsCondensed_iff (X : CondensedSet.{u}) :
    IsQcqsCondensed X ↔ IsQuasiCompactCondensed X ∧ IsQuasiSeparatedCondensed X := Iff.rfl

/-- The qcqs property for condensed sets is invariant under isomorphism. -/
theorem isQcqsCondensed_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y) (hX : IsQcqsCondensed X) :
    IsQcqsCondensed Y :=
  ⟨isQuasiCompactCondensed_of_iso e hX.1, isQuasiSeparatedCondensed_of_iso e hX.2⟩

/-- Isomorphic condensed sets are simultaneously qcqs. -/
theorem isQcqsCondensed_iff_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y) :
    IsQcqsCondensed X ↔ IsQcqsCondensed Y :=
  ⟨isQcqsCondensed_of_iso e, isQcqsCondensed_of_iso e.symm⟩

end CoreDefinitions

section EffectiveEpiAndCoproducts

/-- In `CondensedSet.{u}`, a morphism is an effective epimorphism iff it is an epimorphism. -/
theorem condensedSet_effectiveEpi_iff_epi {X Y : CondensedSet.{u}} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Epi f :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ (isRegularEpi_iff_effectiveEpi f).mp
    (IsRegularEpiCategory.regularEpiOfEpi f)⟩

private theorem types_surjective_of_isPullback_fst {P Z A B : Type v}
    {fst : P ⟶ Z} {snd : P ⟶ A} {g : Z ⟶ B} {f : A ⟶ B}
    (hp : IsPullback fst snd g f) (hf : Function.Surjective f) : Function.Surjective fst := fun z ↦
  let ⟨a, ha⟩ := hf (g z)
  ⟨(PullbackCone.IsLimit.equivPullbackObj hp.isLimit).symm ⟨(z, a), ha.symm⟩,
    PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst hp.isLimit ⟨(z, a), ha.symm⟩⟩

/-- In `CondensedSet.{u}`, epimorphisms are stable under pullback along any `IsPullback` square. -/
theorem condensedSet_epi_of_isPullback_fst {P Z X Y : CondensedSet.{u}}
    {fst : P ⟶ Z} {snd : P ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (hp : IsPullback fst snd g f) [hf : Epi f] : Epi fst := by
  rw [CondensedSet.epi_iff_surjective_on_stonean] at hf ⊢
  exact fun S ↦ types_surjective_of_isPullback_fst
    (hp.map (sheafToPresheaf (coherentTopology CompHaus.{u}) (Type (u + 1)) ⋙
      (evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj (op S.compHaus))) (hf S)

private instance small_discrete_of_small {ι : Type w} [Small.{u + 1} ι] :
    Small.{u + 1} (Discrete ι) :=
  small_of_surjective (f := Discrete.mk) fun ⟨a⟩ ↦ ⟨a, rfl⟩

private instance hasColimitsOfShape_discrete_sheaf {ι : Type w} [Small.{u + 1} ι] :
    HasColimitsOfShape (Discrete ι) CondensedSet.{u} := inferInstance

/-- Every `(u + 1)`-small colimit cofan in `CondensedSet.{u}` is a van Kampen colimit. -/
theorem condensedSet_isVanKampen_cofan {ι : Type w} [Small.{u + 1} ι]
    {X : ι → CondensedSet.{u}} {c : Cofan X} (hc : IsColimit c) : IsVanKampenColimit c := by
  let J := coherentTopology CompHaus.{u}; let L := presheafToSheaf J (Type (u + 1))
  let adj := sheafificationAdjunction J (Type (u + 1))
  let F_pre := Discrete.functor X ⋙ sheafToPresheaf J (Type (u + 1))
  let c_pre := colimit.cocone F_pre
  have hc_vk_pre : IsVanKampenColimit c_pre :=
    isVanKampenColimit_of_evaluation F_pre c_pre fun x ↦ by
      let ev := (evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj x
      let e_x : Discrete.functor (fun i ↦ (X i).obj.obj x) ≅ F_pre ⋙ ev :=
        Discrete.natIso fun _ ↦ Iso.refl _
      exact (IsVanKampenColimit.precompose_isIso_iff e_x.hom).mp
        (Types.isVanKampenColimit_of_isColimit_cofan ((IsColimit.precomposeHomEquiv e_x _).symm
          (isColimitOfPreserves ev (colimit.isColimit F_pre))))
  let β : F_pre ⋙ L ≅ Discrete.functor X := Functor.isoWhiskerLeft _ (asIso adj.counit)
  have hc' := (IsColimit.precomposeHomEquiv β.symm _).symm
    (isColimitOfPreserves L (colimit.isColimit F_pre))
  exact ((IsVanKampenColimit.precompose_isIso_iff β.inv).mpr
    (hc_vk_pre.map_reflective adj)).of_iso (hc'.uniqueUpToIso hc)

/-- Every `(u + 1)`-small colimit cofan in `CondensedSet.{u}` is a universal colimit. -/
theorem condensedSet_isUniversal_cofan {ι : Type w} [Small.{u + 1} ι]
    {X : ι → CondensedSet.{u}} {c : Cofan X} (hc : IsColimit c) : IsUniversalColimit c :=
  (condensedSet_isVanKampen_cofan hc).isUniversal

private theorem universalCofan_pullback_fst_isColimit {ι : Type w} [Small.{u + 1} ι]
    {X : ι → CondensedSet.{u}} {Z : CondensedSet.{u}} (g : Z ⟶ ∐ X) :
    Nonempty (IsColimit (Cofan.mk Z (fun a ↦ pullback.fst g (Sigma.ι X a)))) :=
  (condensedSet_isUniversal_cofan (coproductIsCoproduct X)).nonempty_isColimit_of_isPullback_left
    (Sigma.ι X) (𝟙 _) g (fun a ↦ pullback.fst g (Sigma.ι X a))
    (fun a ↦ pullback.snd g (Sigma.ι X a)) (fun a ↦ IsPullback.of_hasPullback g (Sigma.ι X a))
    (IsPullback.of_id_fst (f := g)) _ (Iso.refl Z)
    (he₂ := fun _ ↦ by simpa using pullback.condition)

/-- A `(u + 1)`-small family in `CondensedSet.{u}` is effective epimorphic iff `Sigma.desc π` is
an epimorphism. -/
theorem condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc {ι : Type w} [Small.{u + 1} ι]
    {B : CondensedSet.{u}} (Y : ι → CondensedSet.{u}) (π : (i : ι) → Y i ⟶ B) :
    EffectiveEpiFamily Y π ↔ Epi (Sigma.desc π) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have heff : EffectiveEpi (Sigma.desc π) := (condensedSet_effectiveEpi_iff_epi _).mpr inferInstance
  have h_epi_pullback : ∀ {Z : CondensedSet.{u}} (g : Z ⟶ ∐ Y),
      Epi (Sigma.desc fun a ↦ pullback.fst g (Sigma.ι Y a)) := fun g ↦ by
    have : IsIso (Sigma.desc fun a ↦ pullback.fst g (Sigma.ι Y a)) :=
      (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
        (Cofan.mk _ (fun a ↦ pullback.fst g (Sigma.ι Y a)))).mp
        (universalCofan_pullback_fst_isColimit g)
    exact inferInstance
  exact ⟨⟨effectiveEpiFamilyStructOfEffectiveEpiDesc Y π⟩⟩

/-- Effective epimorphic families in `CondensedSet.{u}` are stable under componentwise pullback. -/
theorem condensedSet_effectiveEpiFamily_of_isPullback {ι : Type w} [Small.{u + 1} ι]
    {B B' : CondensedSet.{u}} {g : B' ⟶ B} {X P : ι → CondensedSet.{u}}
    {π : (i : ι) → X i ⟶ B} {fst : (i : ι) → P i ⟶ B'} {snd : (i : ι) → P i ⟶ X i}
    (hp : ∀ i, IsPullback (fst i) (snd i) g (π i)) [EffectiveEpiFamily X π] :
    EffectiveEpiFamily P fst := by
  rw [condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc]
  have hpi : Epi (Sigma.desc π) := inferInstance
  let c : Cofan P := Cofan.mk (pullback g (Sigma.desc π))
    (fun i ↦ pullback.lift (fst i) (snd i ≫ Sigma.ι X i) (by simp [(hp i).w]))
  have : IsIso (Sigma.desc c.inj) := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc c).mp
    ((condensedSet_isUniversal_cofan (coproductIsCoproduct X)).nonempty_isColimit_of_isPullback_left
      π (Sigma.desc π) g fst snd hp (IsPullback.of_hasPullback g (Sigma.desc π)) c (Iso.refl _))
  have : Epi (pullback.fst g (Sigma.desc π)) :=
    condensedSet_epi_of_isPullback_fst (IsPullback.of_hasPullback g (Sigma.desc π))
  rw [show Sigma.desc fst = Sigma.desc c.inj ≫ pullback.fst g (Sigma.desc π) by ext i; simp [c]]
  exact epi_comp _ _

/-- Pullback of a `(u + 1)`-small effective epimorphic family in `CondensedSet.{u}` is effective
epimorphic. -/
theorem condensedSet_effectiveEpiFamily_pullback_fst {ι : Type w} [Small.{u + 1} ι]
    {B B' : CondensedSet.{u}} (g : B' ⟶ B) {X : ι → CondensedSet.{u}} (π : (i : ι) → X i ⟶ B)
    [EffectiveEpiFamily X π] :
    EffectiveEpiFamily (fun i ↦ pullback g (π i)) (fun i ↦ pullback.fst g (π i)) :=
  condensedSet_effectiveEpiFamily_of_isPullback fun i ↦ IsPullback.of_hasPullback g (π i)

end EffectiveEpiAndCoproducts

section QuasiCompactCriteria

private noncomputable def condensedHomEquiv (K : CompHaus.{u}) (Y : CondensedSet.{u}) :
    (K.toCondensed ⟶ Y) ≃ Y.obj.obj (op K) :=
  GrothendieckTopology.uliftYonedaEquiv.{u + 1} (coherentTopology CompHaus.{u})

private theorem condensedHomEquiv_symm_naturality_right (K : CompHaus.{u})
    {Y Z : CondensedSet.{u}} (f : Y ⟶ Z) (x : Y.obj.obj (op K)) :
    (condensedHomEquiv K Y).symm x ≫ f = (condensedHomEquiv K Z).symm (f.hom.app (op K) x) :=
  GrothendieckTopology.uliftYonedaEquiv_symm_naturality_right
    (coherentTopology CompHaus.{u}) K f x

private theorem condensedHomEquiv_comp {K : CompHaus.{u}} {Y Z : CondensedSet.{u}}
    (a : K.toCondensed ⟶ Y) (b : Y ⟶ Z) :
    condensedHomEquiv K Z (a ≫ b) = b.hom.app (op K) (condensedHomEquiv K Y a) := rfl

private theorem condensedHomEquiv_map {S K : CompHaus.{u}} (f : S ⟶ K) :
    condensedHomEquiv S K.toCondensed (compHausToCondensed.map f) = ⟨f⟩ :=
  GrothendieckTopology.uliftYonedaEquiv_uliftYoneda_map.{u + 1}
    (coherentTopology CompHaus.{u}) f

private theorem condensedHomEquiv_symm_map_hom {S K : CompHaus.{u}} (f : S ⟶ K) :
    (condensedHomEquiv S K.toCondensed).symm ⟨f⟩ = compHausToCondensed.map f :=
  (condensedHomEquiv S K.toCondensed).injective
    ((Equiv.apply_symm_apply _ _).trans (condensedHomEquiv_map f).symm)

/-- Every compact Hausdorff space `K : CompHaus.{u}` represents a quasi-compact condensed set. -/
theorem isQuasiCompactCondensed_of_compHaus (K : CompHaus.{u}) :
    IsQuasiCompactCondensed K.toCondensed := by
  classical
  rw [isQuasiCompactCondensed_iff, TauCeti.Topos.isQuasicompact_iff]
  intro ι Y π hπ
  let J := coherentTopology CompHaus.{u}
  let F_pre := Discrete.functor Y ⋙ sheafToPresheaf J (Type (u + 1))
  let c_pre := colimit.cocone F_pre
  have hc_sh := Sheaf.isColimitSheafifyCocone c_pre (colimit.isColimit F_pre)
  let e : (∐ Y) ≅ (Sheaf.sheafifyCocone c_pre).pt :=
    (coproductIsCoproduct Y).coconePointUniqueUpToIso hc_sh
  have : Epi (Sigma.desc π) := inferInstance; have : Epi (e.inv ≫ Sigma.desc π) := epi_comp _ _
  let f₁ : c_pre.pt ⟶ (Sheaf.sheafifyCocone c_pre).pt.obj := CategoryTheory.toSheafify J c_pre.pt
  let ψ : c_pre.pt ⟶ K.toCondensed.obj := f₁ ≫ (e.inv ≫ Sigma.desc π).hom
  have hloc_ψ : Presheaf.IsLocallySurjective J ψ :=
    have : Presheaf.IsLocallySurjective J f₁ :=
      inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J c_pre.pt))
    have : Presheaf.IsLocallySurjective J (e.inv ≫ Sigma.desc π).hom :=
      (Sheaf.isLocallySurjective_iff_epi' (A := Type (u + 1)) _).mpr inferInstance
    Presheaf.isLocallySurjective_comp J f₁ (e.inv ≫ Sigma.desc π).hom
  have hmem := hloc_ψ.imageSieve_mem (⟨𝟙 K⟩ : K.toCondensed.obj.obj (op K))
  rw [coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily] at hmem
  obtain ⟨α, _, Z, f, _, hf_mem⟩ := hmem
  have := Fintype.ofFinite α
  choose t ht using fun a ↦ hf_mem a
  have hsurj (a : α) : ∃ (i : ι) (y : (Y i).obj.obj (op (Z a))),
      (c_pre.ι.app ⟨i⟩).app (op (Z a)) y = t a := by
    let ev := (evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj (op (Z a))
    let iso : Discrete.functor (fun i ↦ (Y i).obj.obj (op (Z a))) ≅ F_pre ⋙ ev :=
      Discrete.natIso fun _ ↦ Iso.refl _
    exact Cofan.inj_jointly_surjective_of_isColimit (IsColimit.ofIsoColimit
      ((IsColimit.precomposeHomEquiv iso _).symm
        (isColimitOfPreserves ev (colimit.isColimit F_pre)))
      (Cocone.ext (Iso.refl _) fun ⟨_⟩ ↦ rfl)) (t a)
  choose idx y hy using hsurj
  have hlift (a : α) :
      (condensedHomEquiv (Z a) (Y (idx a))).symm (y a) ≫ π (idx a) =
        compHausToCondensed.map (f a) := by
    have hcomp_sh :
        ((Sheaf.sheafifyCocone c_pre).ι.app ⟨idx a⟩) ≫ (e.inv ≫ Sigma.desc π) = π (idx a) := by
      have he_fac : Sigma.ι Y (idx a) ≫ e.hom = (Sheaf.sheafifyCocone c_pre).ι.app ⟨idx a⟩ :=
        IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct Y) hc_sh ⟨idx a⟩
      rw [← he_fac, Category.assoc, e.hom_inv_id_assoc, Sigma.ι_comp_desc]
    have hcomp : (c_pre.ι.app ⟨idx a⟩ ≫ CategoryTheory.toSheafify J c_pre.pt) ≫
        (e.inv ≫ Sigma.desc π).hom = (π (idx a)).hom := by
      have hc0 := congrArg InducedCategory.Hom.hom hcomp_sh
      rwa [ObjectProperty.FullSubcategory.comp_hom, Sheaf.sheafifyCocone_ι_app_val] at hc0
    have hval : (π (idx a)).hom.app (op (Z a)) (y a) =
        (⟨f a⟩ : K.toCondensed.obj.obj (op (Z a))) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op (Z a))) (y a)
      dsimp at h1; rw [← h1]
      change ψ.app (op (Z a)) ((c_pre.ι.app ⟨idx a⟩).app (op (Z a)) (y a)) = ⟨f a⟩
      rw [hy a, ht a]; rfl
    rw [condensedHomEquiv_symm_naturality_right, hval, condensedHomEquiv_symm_map_hom]
  let s : Finset ι := Finset.univ.image idx
  refine ⟨s, (condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc _ _).mpr ?_⟩
  have : Epi (compHausToCondensed.map (Sigma.desc f)) :=
    Functor.map_epi compHausToCondensed (Sigma.desc f)
  let isoZ := (PreservesCoproduct.iso compHausToCondensed Z).symm
  have hepi_desc_f : Epi (Sigma.desc (fun a ↦ compHausToCondensed.map (f a))) := by
    rw [show Sigma.desc (fun a ↦ compHausToCondensed.map (f a)) =
      isoZ.hom ≫ compHausToCondensed.map (Sigma.desc f) by ext a; simp [isoZ]]
    exact epi_comp _ _
  let u : (∐ fun a : α ↦ (Z a).toCondensed) ⟶ ∐ (fun j : s ↦ Y j) :=
    Sigma.desc fun a ↦ (condensedHomEquiv (Z a) (Y (idx a))).symm (y a) ≫
      Sigma.ι (fun j : s ↦ Y j) ⟨idx a, Finset.mem_image_of_mem idx (Finset.mem_univ a)⟩
  have hfac_s : u ≫ Sigma.desc (fun j : s ↦ π j) =
      Sigma.desc (fun a ↦ compHausToCondensed.map (f a)) := Sigma.hom_ext _ _ fun a ↦ by
    simp only [u, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]; exact hlift a
  rw [← hfac_s] at hepi_desc_f; exact epi_of_epi u _

/-- Every profinite space `S : Profinite.{u}` represents a quasi-compact condensed set. -/
theorem isQuasiCompactCondensed_of_profinite (S : Profinite.{u}) :
    IsQuasiCompactCondensed S.toCondensed :=
  isQuasiCompactCondensed_of_compHaus (profiniteToCompHaus.obj S)

/-- Every Stonean space `S : Stonean.{u}` represents a quasi-compact condensed set. -/
theorem isQuasiCompactCondensed_of_stonean (S : Stonean.{u}) :
    IsQuasiCompactCondensed S.toCondensed :=
  isQuasiCompactCondensed_of_compHaus (Stonean.toCompHaus.obj S)

/-- An epimorphic image in `CondensedSet.{u}` of a quasi-compact condensed set is quasi-compact.
-/
theorem isQuasiCompactCondensed_of_epi {X Y : CondensedSet.{u}} (p : X ⟶ Y) [Epi p]
    (hX : IsQuasiCompactCondensed X) : IsQuasiCompactCondensed Y := by
  rw [isQuasiCompactCondensed_iff, TauCeti.Topos.isQuasicompact_iff] at hX ⊢
  intro ι Z π _
  obtain ⟨s, hs⟩ := hX (fun i ↦ pullback p (π i)) (fun i ↦ pullback.fst p (π i))
    (condensedSet_effectiveEpiFamily_pullback_fst p π)
  refine ⟨s, (condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc _ _).mpr ?_⟩
  have hepi_comp : Epi ((Sigma.desc fun i : s ↦ pullback.fst p (π i)) ≫ p) := epi_comp _ _
  have hfac : (Sigma.desc fun i : s ↦ pullback.fst p (π i)) ≫ p =
      Sigma.desc (fun i : s ↦ pullback.snd p (π i) ≫ Sigma.ι (fun j : s ↦ Z j) i) ≫
        Sigma.desc (fun i : s ↦ π i) := by ext i; simp [pullback.condition]
  rw [hfac] at hepi_comp
  exact epi_of_epi (Sigma.desc fun i : s ↦ pullback.snd p (π i) ≫ Sigma.ι (fun j : s ↦ Z j) i) _

/-- A condensed set `X : CondensedSet.{u}` is quasi-compact if and only if it admits an
epimorphism from `S.toCondensed` for some Stonean space `S : Stonean.{u}`. -/
theorem isQuasiCompactCondensed_stoneanSurjection_iff (X : CondensedSet.{u}) :
    IsQuasiCompactCondensed X ↔ ∃ (S : Stonean.{u}) (π : S.toCondensed ⟶ X), Epi π := by
  refine ⟨fun hX ↦ ?_, fun ⟨S, π, _⟩ ↦ isQuasiCompactCondensed_of_epi π
    (isQuasiCompactCondensed_of_stonean S)⟩
  let ι : Type (u + 1) := (S : Stonean.{u}) × (S.toCondensed ⟶ X)
  let Y : ι → CondensedSet.{u} := fun i ↦ i.1.toCondensed
  have heff : EffectiveEpiFamily Y (fun i ↦ i.2) := by
    rw [condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc,
      CondensedSet.epi_iff_surjective_on_stonean]
    intro T x
    let idx : ι := ⟨T, (condensedHomEquiv T.compHaus X).symm x⟩
    refine ⟨(Sigma.ι Y idx).hom.app (op T.compHaus) (⟨𝟙 T.compHaus⟩ : (Y idx).obj.obj _), ?_⟩
    have hid : ((Sigma.ι Y idx).hom.app (op T.compHaus) ≫
        (Sigma.desc (fun i : ι ↦ i.2)).hom.app (op T.compHaus))
          (⟨𝟙 T.compHaus⟩ : (Y idx).obj.obj _) =
        idx.2.hom.app (op T.compHaus) (⟨𝟙 T.compHaus⟩ : (Y idx).obj.obj _) := by
      rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Sigma.ι_comp_desc]
    exact hid.trans (Equiv.apply_symm_apply (condensedHomEquiv T.compHaus X) x)
  obtain ⟨s, hs⟩ := (TauCeti.Topos.isQuasicompact_iff X).mp hX Y (fun i ↦ i.2) heff
  have := Fintype.ofFinite s; obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  have hepi_s := (condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc _ _).mp hs
  have : PreservesFiniteCoproducts stoneanToCondensed.{u} :=
    comp_preservesFiniteCoproducts Stonean.toCompHaus compHausToCondensed
  let isoS := (PreservesCoproduct.iso stoneanToCondensed (fun k : Fin n ↦ (e.symm k).1.1)).symm
  let u_reidx : (∐ fun i : s ↦ i.1.1.toCondensed) ⟶
      ∐ fun k : Fin n ↦ (e.symm k).1.1.toCondensed :=
    Sigma.desc fun i ↦ eqToHom (by simp) ≫
      Sigma.ι (fun k : Fin n ↦ (e.symm k).1.1.toCondensed) (e i)
  have hu_eq : u_reidx ≫ Sigma.desc (fun k : Fin n ↦ (e.symm k).1.2) =
      Sigma.desc (fun i : s ↦ i.1.2) := Sigma.hom_ext _ _ fun i ↦ by
    simp only [u_reidx, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]
    have hsub : ∀ {j : s} (hj : j = i),
        eqToHom (congrArg (fun k : s ↦ k.1.1.toCondensed) hj.symm) ≫ j.1.2 = i.1.2 := by
      rintro j rfl; simp
    exact hsub (e.symm_apply_apply i)
  have hepi_fin : Epi (Sigma.desc (fun k : Fin n ↦ (e.symm k).1.2)) := by
    rw [← hu_eq] at hepi_s; exact epi_of_epi u_reidx _
  exact ⟨∐ (fun k : Fin n ↦ (e.symm k).1.1),
    isoS.inv ≫ Sigma.desc (fun k : Fin n ↦ (e.symm k).1.2), epi_comp _ _⟩

/-- A condensed set `X : CondensedSet.{u}` is quasi-compact if and only if it admits an
epimorphism from `S.toCondensed` for some profinite space `S : Profinite.{u}`. -/
theorem isQuasiCompactCondensed_profiniteSurjection_iff (X : CondensedSet.{u}) :
    IsQuasiCompactCondensed X ↔ ∃ (S : Profinite.{u}) (π : S.toCondensed ⟶ X), Epi π :=
  ⟨fun hX ↦ let ⟨S, π, hπ⟩ := (isQuasiCompactCondensed_stoneanSurjection_iff X).mp hX
    ⟨Stonean.toProfinite.obj S, π, hπ⟩,
   fun ⟨S, π, _⟩ ↦ isQuasiCompactCondensed_of_epi π (isQuasiCompactCondensed_of_profinite S)⟩

/-- A condensed set `X : CondensedSet.{u}` is quasi-compact if and only if it admits an
epimorphism from `K.toCondensed` for some compact Hausdorff space `K : CompHaus.{u}`. -/
theorem isQuasiCompactCondensed_compHausSurjection_iff (X : CondensedSet.{u}) :
    IsQuasiCompactCondensed X ↔ ∃ (K : CompHaus.{u}) (π : K.toCondensed ⟶ X), Epi π :=
  ⟨fun hX ↦ let ⟨S, π, hπ⟩ := (isQuasiCompactCondensed_stoneanSurjection_iff X).mp hX
    ⟨S.compHaus, π, hπ⟩,
   fun ⟨K, π, _⟩ ↦ isQuasiCompactCondensed_of_epi π (isQuasiCompactCondensed_of_compHaus K)⟩

private theorem condensedSet_epi_pullback_map {A B X Y Z : CondensedSet.{u}}
    {f : A ⟶ Z} {g : B ⟶ Z} {pA : X ⟶ A} {pB : Y ⟶ B} [hpA : Epi pA] [hpB : Epi pB] :
    Epi (pullback.map (pA ≫ f) (pB ≫ g) f g pA pB (𝟙 Z) (by simp) (by simp)) := by
  rw [CondensedSet.epi_iff_surjective_on_stonean] at hpA hpB ⊢
  intro S x
  let ev := sheafToPresheaf (coherentTopology CompHaus.{u}) (Type (u + 1)) ⋙
    (evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj (op S.compHaus)
  have hpb1 := isLimitMapConePullbackConeEquiv ev
    (pullback.condition (f := pA ≫ f) (g := pB ≫ g))
    (isLimitOfPreserves ev (pullbackIsPullback (pA ≫ f) (pB ≫ g)))
  have hpb2 := isLimitMapConePullbackConeEquiv ev
    (pullback.condition (f := f) (g := g)) (isLimitOfPreserves ev (pullbackIsPullback f g))
  let eqv1 := PullbackCone.IsLimit.equivPullbackObj hpb1
  let eqv2 := PullbackCone.IsLimit.equivPullbackObj hpb2
  obtain ⟨xA, hxA⟩ := hpA S (eqv2 x).1.1; obtain ⟨xB, hxB⟩ := hpB S (eqv2 x).1.2
  have hcond : ((pA ≫ f).hom.app (op S.compHaus)) xA = ((pB ≫ g).hom.app (op S.compHaus)) xB := by
    change f.hom.app (op S.compHaus) (pA.hom.app (op S.compHaus) xA) =
      g.hom.app (op S.compHaus) (pB.hom.app (op S.compHaus) xB)
    rw [hxA, hxB]; exact (eqv2 x).2
  let w := eqv1.symm ⟨(xA, xB), hcond⟩
  refine ⟨w, eqv2.injective (Subtype.ext (Prod.ext ?_ ?_))⟩
  · rw [PullbackCone.IsLimit.equivPullbackObj_apply_fst]
    have h1 : ev.map (pullback.fst f g) (ev.map (pullback.map (pA ≫ f) (pB ≫ g) f g pA pB
        (𝟙 Z) (by simp) (by simp)) w) =
        pA.hom.app (op S.compHaus) (ev.map (pullback.fst (pA ≫ f) (pB ≫ g)) w) := by
      rw [← ConcreteCategory.comp_apply, ← ev.map_comp, pullback.lift_fst]; rfl
    have hw1 : ev.map (pullback.fst (pA ≫ f) (pB ≫ g)) w = xA :=
      PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst hpb1 ⟨(xA, xB), hcond⟩
    change ev.map (pullback.fst f g) (ev.map _ w) = (eqv2 x).1.1; rw [h1, hw1, hxA]
  · rw [PullbackCone.IsLimit.equivPullbackObj_apply_snd]
    have h2 : ev.map (pullback.snd f g) (ev.map (pullback.map (pA ≫ f) (pB ≫ g) f g pA pB
        (𝟙 Z) (by simp) (by simp)) w) =
        pB.hom.app (op S.compHaus) (ev.map (pullback.snd (pA ≫ f) (pB ≫ g)) w) := by
      rw [← ConcreteCategory.comp_apply, ← ev.map_comp, pullback.lift_snd]; rfl
    have hw2 : ev.map (pullback.snd (pA ≫ f) (pB ≫ g)) w = xB :=
      PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd hpb1 ⟨(xA, xB), hcond⟩
    change ev.map (pullback.snd f g) (ev.map _ w) = (eqv2 x).1.2; rw [h2, hw2, hxB]

/-- A condensed set `X : CondensedSet.{u}` is quasi-separated if and only if every fiber product
of profinite condensed sets over `X` is quasi-compact. -/
theorem isQuasiSeparatedCondensed_pullbackQc_iff (X : CondensedSet.{u}) :
    IsQuasiSeparatedCondensed X ↔
      ∀ (S T : Profinite.{u}) (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X),
        IsQuasiCompactCondensed (pullback f g) := by
  refine ⟨fun hX S T f g ↦ (TauCeti.Topos.isQuasiseparated_iff X).mp hX f g
    (pullback.fst f g) (pullback.snd f g) (IsPullback.of_hasPullback f g)
    (isQuasiCompactCondensed_of_profinite S) (isQuasiCompactCondensed_of_profinite T), fun hpb ↦ ?_⟩
  rw [isQuasiSeparatedCondensed_iff, TauCeti.Topos.isQuasiseparated_iff]
  intro Y Z W f g fst snd hp hY hZ
  obtain ⟨S, πY, _⟩ := (isQuasiCompactCondensed_profiniteSurjection_iff Y).mp hY
  obtain ⟨T, πZ, _⟩ := (isQuasiCompactCondensed_profiniteSurjection_iff Z).mp hZ
  let m : pullback (πY ≫ f) (πZ ≫ g) ⟶ pullback f g :=
    pullback.map (πY ≫ f) (πZ ≫ g) f g πY πZ (𝟙 X) (by simp) (by simp)
  have : Epi m := condensedSet_epi_pullback_map
  exact isQuasiCompactCondensed_of_iso hp.isoPullback.symm
    (isQuasiCompactCondensed_of_epi m (hpb S T (πY ≫ f) (πZ ≫ g)))

/-- Subobjects of a quasi-separated condensed set are quasi-separated. -/
theorem isQuasiSeparatedCondensed_of_mono {X Y : CondensedSet.{u}} (m : X ⟶ Y) [Mono m]
    (hY : IsQuasiSeparatedCondensed Y) : IsQuasiSeparatedCondensed X := by
  rw [isQuasiSeparatedCondensed_iff, TauCeti.Topos.isQuasiseparated_iff] at hY ⊢
  intro A B W f g fst snd hp hA hB
  exact hY (f ≫ m) (g ≫ m) fst snd (isPullback_comp_right_of_mono hp m) hA hB

end QuasiCompactCriteria

section ClosureProperties

private instance preservesLimitsOfShape_compHausToCondensed
    {K : Type w} [Category.{v} K] : PreservesLimitsOfShape K compHausToCondensed.{u} :=
  inferInstanceAs <| PreservesLimitsOfShape K ((coherentTopology CompHaus.{u}).uliftYoneda.{u + 1})

private instance small_of_finite_type {β : Type w} [Finite β] : Small.{u + 1} β :=
  let ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  small_of_surjective (f := e.symm) e.symm.surjective

/-- Every compact Hausdorff space `K : CompHaus.{u}` represents a quasi-separated condensed set. -/
theorem isQuasiSeparatedCondensed_of_compHaus (K : CompHaus.{u}) :
    IsQuasiSeparatedCondensed K.toCondensed := by
  rw [isQuasiSeparatedCondensed_pullbackQc_iff]
  intro S T f g
  let f' : (profiniteToCompHaus.obj S).toCondensed ⟶ K.toCondensed := f
  let g' : (profiniteToCompHaus.obj T).toCondensed ⟶ K.toCondensed := g
  let f₀ := compHausToCondensed.preimage f'; let g₀ := compHausToCondensed.preimage g'
  exact isQuasiCompactCondensed_of_iso (PreservesPullback.iso compHausToCondensed f₀ g₀ ≪≫
      (pullback.congrHom (compHausToCondensed.map_preimage f').symm
        (compHausToCondensed.map_preimage g').symm).symm)
    (isQuasiCompactCondensed_of_compHaus (pullback f₀ g₀))

/-- Every compact Hausdorff space `K : CompHaus.{u}` represents a qcqs condensed set. -/
theorem isQcqsCondensed_of_compHaus (K : CompHaus.{u}) : IsQcqsCondensed K.toCondensed :=
  ⟨isQuasiCompactCondensed_of_compHaus K, isQuasiSeparatedCondensed_of_compHaus K⟩

/-- Every profinite space `S : Profinite.{u}` represents a quasi-separated condensed set. -/
theorem isQuasiSeparatedCondensed_of_profinite (S : Profinite.{u}) :
    IsQuasiSeparatedCondensed S.toCondensed :=
  isQuasiSeparatedCondensed_of_compHaus (profiniteToCompHaus.obj S)

/-- Every profinite space `S : Profinite.{u}` represents a qcqs condensed set. -/
theorem isQcqsCondensed_of_profinite (S : Profinite.{u}) : IsQcqsCondensed S.toCondensed :=
  ⟨isQuasiCompactCondensed_of_profinite S, isQuasiSeparatedCondensed_of_profinite S⟩

/-- Every Stonean space `S : Stonean.{u}` represents a quasi-separated condensed set. -/
theorem isQuasiSeparatedCondensed_of_stonean (S : Stonean.{u}) :
    IsQuasiSeparatedCondensed S.toCondensed :=
  isQuasiSeparatedCondensed_of_compHaus (Stonean.toCompHaus.obj S)

/-- Every Stonean space `S : Stonean.{u}` represents a qcqs condensed set. -/
theorem isQcqsCondensed_of_stonean (S : Stonean.{u}) : IsQcqsCondensed S.toCondensed :=
  ⟨isQuasiCompactCondensed_of_stonean S, isQuasiSeparatedCondensed_of_stonean S⟩

/-- The initial condensed set `⊥_ CondensedSet.{u}` is quasi-compact. -/
theorem isQuasiCompactCondensed_initial : IsQuasiCompactCondensed (⊥_ CondensedSet.{u}) :=
  TauCeti.Topos.isQuasicompact_of_isInitial initialIsInitial

/-- The initial condensed set `⊥_ CondensedSet.{u}` is quasi-separated. -/
theorem isQuasiSeparatedCondensed_initial : IsQuasiSeparatedCondensed (⊥_ CondensedSet.{u}) :=
  isQuasiSeparatedCondensed_of_iso (PreservesInitial.iso compHausToCondensed.{u})
    (isQuasiSeparatedCondensed_of_compHaus (⊥_ CompHaus.{u}))

/-- The initial condensed set `⊥_ CondensedSet.{u}` is qcqs. -/
theorem isQcqsCondensed_initial : IsQcqsCondensed (⊥_ CondensedSet.{u}) :=
  ⟨isQuasiCompactCondensed_initial, isQuasiSeparatedCondensed_initial⟩

/-- The terminal condensed set `⊤_ CondensedSet.{u}` is quasi-compact. -/
theorem isQuasiCompactCondensed_terminal : IsQuasiCompactCondensed (⊤_ CondensedSet.{u}) :=
  isQuasiCompactCondensed_of_iso (PreservesTerminal.iso compHausToCondensed.{u})
    (isQuasiCompactCondensed_of_compHaus (⊤_ CompHaus.{u}))

/-- The terminal condensed set `⊤_ CondensedSet.{u}` is quasi-separated. -/
theorem isQuasiSeparatedCondensed_terminal : IsQuasiSeparatedCondensed (⊤_ CondensedSet.{u}) :=
  isQuasiSeparatedCondensed_of_iso (PreservesTerminal.iso compHausToCondensed.{u})
    (isQuasiSeparatedCondensed_of_compHaus (⊤_ CompHaus.{u}))

/-- The terminal condensed set `⊤_ CondensedSet.{u}` is qcqs. -/
theorem isQcqsCondensed_terminal : IsQcqsCondensed (⊤_ CondensedSet.{u}) :=
  ⟨isQuasiCompactCondensed_terminal, isQuasiSeparatedCondensed_terminal⟩

/-- Fiber products of qc condensed sets over a qs base are quasi-compact. -/
theorem isQuasiCompactCondensed_pullback {X Y Z : CondensedSet.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hX : IsQuasiCompactCondensed X) (hY : IsQuasiCompactCondensed Y)
    (hZ : IsQuasiSeparatedCondensed Z) : IsQuasiCompactCondensed (pullback f g) :=
  (TauCeti.Topos.isQuasiseparated_iff Z).mp hZ f g (pullback.fst f g) (pullback.snd f g)
    (IsPullback.of_hasPullback f g) hX hY

/-- Fiber products of quasi-separated condensed sets over any base are quasi-separated. -/
theorem isQuasiSeparatedCondensed_pullback {X Y Z : CondensedSet.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hX : IsQuasiSeparatedCondensed X)
    (hY : IsQuasiSeparatedCondensed Y) : IsQuasiSeparatedCondensed (pullback f g) := by
  rw [isQuasiSeparatedCondensed_pullbackQc_iff]
  intro S T u v
  let S₀ := profiniteToCompHaus.obj S; let T₀ := profiniteToCompHaus.obj T
  let u' : S₀.toCondensed ⟶ pullback f g := u; let v' : T₀.toCondensed ⟶ pullback f g := v
  let u₁ := u' ≫ pullback.fst f g; let v₁ := v' ≫ pullback.fst f g
  let u₂ := u' ≫ pullback.snd f g; let v₂ := v' ≫ pullback.snd f g
  let B : CondensedSet.{u} := S₀.toCondensed ⨯ T₀.toCondensed
  let p₁ : pullback u₁ v₁ ⟶ B := prod.lift (pullback.fst u₁ v₁) (pullback.snd u₁ v₁)
  let p₂ : pullback u₂ v₂ ⟶ B := prod.lift (pullback.fst u₂ v₂) (pullback.snd u₂ v₂)
  have hfst : pullback.fst p₁ p₂ ≫ pullback.fst u₁ v₁ =
      pullback.snd p₁ p₂ ≫ pullback.fst u₂ v₂ := by
    simpa [p₁, p₂] using pullback.condition (f := p₁) (g := p₂) =≫ prod.fst
  have hsnd : pullback.fst p₁ p₂ ≫ pullback.snd u₁ v₁ =
      pullback.snd p₁ p₂ ≫ pullback.snd u₂ v₂ := by
    simpa [p₁, p₂] using pullback.condition (f := p₁) (g := p₂) =≫ prod.snd
  have hcomp_uv : (pullback.fst p₁ p₂ ≫ pullback.fst u₁ v₁) ≫ u' =
      (pullback.fst p₁ p₂ ≫ pullback.snd u₁ v₁) ≫ v' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      exact congrArg (pullback.fst p₁ p₂ ≫ ·) (pullback.condition (f := u₁) (g := v₁))
    · change (pullback.fst p₁ p₂ ≫ pullback.fst u₁ v₁) ≫ u₂ =
        (pullback.fst p₁ p₂ ≫ pullback.snd u₁ v₁) ≫ v₂
      rw [hfst, Category.assoc, pullback.condition, ← Category.assoc, ← hsnd]
  let e : pullback p₁ p₂ ≅ pullback u' v' :=
    { hom := pullback.lift (pullback.fst p₁ p₂ ≫ pullback.fst u₁ v₁)
        (pullback.fst p₁ p₂ ≫ pullback.snd u₁ v₁) hcomp_uv
      inv := pullback.lift
        (pullback.lift (pullback.fst u' v') (pullback.snd u' v') (by rw [pullback.condition_assoc]))
        (pullback.lift (pullback.fst u' v') (pullback.snd u' v') (by rw [pullback.condition_assoc]))
        (by ext <;> simp [p₁, p₂])
      hom_inv_id := by apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [hfst, hsnd]
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  exact isQuasiCompactCondensed_of_iso e (isQuasiCompactCondensed_pullback p₁ p₂
    ((isQuasiSeparatedCondensed_pullbackQc_iff X).mp hX S T u₁ v₁)
    ((isQuasiSeparatedCondensed_pullbackQc_iff Y).mp hY S T u₂ v₂)
    (isQuasiSeparatedCondensed_of_iso (PreservesLimitPair.iso compHausToCondensed S₀ T₀)
      (isQuasiSeparatedCondensed_of_compHaus (S₀ ⨯ T₀))))

/-- Fiber products of qcqs condensed sets over a quasi-separated base are qcqs. -/
theorem isQcqsCondensed_pullback {X Y Z : CondensedSet.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hX : IsQcqsCondensed X) (hY : IsQcqsCondensed Y)
    (hZ : IsQuasiSeparatedCondensed Z) : IsQcqsCondensed (pullback f g) :=
  ⟨isQuasiCompactCondensed_pullback f g hX.1 hY.1 hZ,
   isQuasiSeparatedCondensed_pullback f g hX.2 hY.2⟩

private noncomputable def prodIsoPullbackTerminal (X Y : CondensedSet.{u}) :
    X ⨯ Y ≅ pullback (terminal.from X) (terminal.from Y) where
  hom := pullback.lift prod.fst prod.snd (Subsingleton.elim _ _)
  inv := prod.lift (pullback.fst _ _) (pullback.snd _ _)
  hom_inv_id := by apply prod.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- Binary products of quasi-compact condensed sets are quasi-compact. -/
theorem isQuasiCompactCondensed_prod {X Y : CondensedSet.{u}}
    (hX : IsQuasiCompactCondensed X) (hY : IsQuasiCompactCondensed Y) :
    IsQuasiCompactCondensed (X ⨯ Y) :=
  isQuasiCompactCondensed_of_iso (prodIsoPullbackTerminal X Y).symm
    (isQuasiCompactCondensed_pullback (terminal.from X) (terminal.from Y) hX hY
      isQuasiSeparatedCondensed_terminal)

/-- Binary products of quasi-separated condensed sets are quasi-separated. -/
theorem isQuasiSeparatedCondensed_prod {X Y : CondensedSet.{u}}
    (hX : IsQuasiSeparatedCondensed X) (hY : IsQuasiSeparatedCondensed Y) :
    IsQuasiSeparatedCondensed (X ⨯ Y) :=
  isQuasiSeparatedCondensed_of_iso (prodIsoPullbackTerminal X Y).symm
    (isQuasiSeparatedCondensed_pullback (terminal.from X) (terminal.from Y) hX hY)

/-- Binary products of qcqs condensed sets are qcqs. -/
theorem isQcqsCondensed_prod {X Y : CondensedSet.{u}}
    (hX : IsQcqsCondensed X) (hY : IsQcqsCondensed Y) : IsQcqsCondensed (X ⨯ Y) :=
  ⟨isQuasiCompactCondensed_prod hX.1 hY.1, isQuasiSeparatedCondensed_prod hX.2 hY.2⟩

/-- An epimorphic image of a qc condensed set inside a qs condensed set is qcqs. -/
theorem isQcqsCondensed_of_epi_of_qs {X Y : CondensedSet.{u}} (p : X ⟶ Y) [Epi p]
    (hX : IsQuasiCompactCondensed X) (hY : IsQuasiSeparatedCondensed Y) : IsQcqsCondensed Y :=
  ⟨isQuasiCompactCondensed_of_epi p hX, hY⟩

/-- The image of a morphism from a qc condensed set into a qs condensed set is qcqs. -/
theorem isQcqsCondensed_image {X Y : CondensedSet.{u}} (f : X ⟶ Y)
    (hX : IsQuasiCompactCondensed X) (hY : IsQuasiSeparatedCondensed Y) :
    IsQcqsCondensed (image f) :=
  ⟨isQuasiCompactCondensed_of_epi (factorThruImage f) hX,
   isQuasiSeparatedCondensed_of_mono (image.ι f) hY⟩

/-- Finite coproducts of quasi-compact condensed sets are quasi-compact. -/
theorem isQuasiCompactCondensed_sigma {α : Type w} [Finite α] [Small.{u + 1} α]
    {X : α → CondensedSet.{u}} (hX : ∀ a, IsQuasiCompactCondensed (X a)) :
    IsQuasiCompactCondensed (∐ X) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  choose S π hπ using fun k : Fin n ↦
    (isQuasiCompactCondensed_stoneanSurjection_iff (X (e.symm k))).mp (hX (e.symm k))
  have : PreservesFiniteCoproducts stoneanToCondensed.{u} :=
    comp_preservesFiniteCoproducts Stonean.toCompHaus compHausToCondensed
  let p_fin : (∐ fun k : Fin n ↦ (S k).toCondensed) ⟶ ∐ X :=
    Sigma.desc fun k ↦ π k ≫ Sigma.ι X (e.symm k)
  have hepi_pfin : Epi p_fin := ⟨fun {Z} u v h ↦ Sigma.hom_ext _ _ fun a ↦ by
    have hk := Sigma.ι (fun k : Fin n ↦ (S k).toCondensed) (e a) ≫= h
    simp only [p_fin, Sigma.ι_comp_desc_assoc, Category.assoc] at hk
    have : Epi (π (e a)) := hπ (e a)
    exact (show ∀ {b : α}, b = a → Sigma.ι X b ≫ u = Sigma.ι X b ≫ v →
      Sigma.ι X a ≫ u = Sigma.ι X a ≫ v by rintro b rfl; exact id)
      (e.symm_apply_apply a) ((cancel_epi (π (e a))).mp hk)⟩
  exact isQuasiCompactCondensed_of_epi
    ((PreservesCoproduct.iso stoneanToCondensed S).hom ≫ p_fin)
    (isQuasiCompactCondensed_of_stonean (∐ S))

private noncomputable def coprodIsoSigmaBool (X Y : CondensedSet.{u}) :
    X ⨿ Y ≅ ∐ (fun b : Bool ↦ cond b X Y) where
  hom := coprod.desc (Sigma.ι (fun b ↦ cond b X Y) true) (Sigma.ι (fun b ↦ cond b X Y) false)
  inv := Sigma.desc fun b ↦ match b with | true => coprod.inl | false => coprod.inr
  hom_inv_id := by
    apply coprod.hom_ext
    · simp only [coprod.inl_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]; rfl
    · simp only [coprod.inr_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]; rfl
  inv_hom_id := Sigma.hom_ext _ _ fun b ↦ by
    cases b <;> simp only [Sigma.ι_comp_desc_assoc, coprod.inr_desc, coprod.inl_desc,
      Category.comp_id]

/-- Binary coproducts of quasi-compact condensed sets are quasi-compact. -/
theorem isQuasiCompactCondensed_coprod {X Y : CondensedSet.{u}}
    (hX : IsQuasiCompactCondensed X) (hY : IsQuasiCompactCondensed Y) :
    IsQuasiCompactCondensed (X ⨿ Y) :=
  isQuasiCompactCondensed_of_iso (coprodIsoSigmaBool X Y).symm
    (isQuasiCompactCondensed_sigma (Bool.rec hY hX))

private theorem isQuasiCompactCondensed_of_cofan_summand {α : Type w} [Small.{u + 1} α]
    {A : α → CondensedSet.{u}} {c : Cofan A} (hc : IsColimit c)
    (hc_qc : IsQuasiCompactCondensed c.pt) (a : α) : IsQuasiCompactCondensed (A a) := by
  rw [isQuasiCompactCondensed_iff, TauCeti.Topos.isQuasicompact_iff]
  intro ι Y π hπ
  have hvk := condensedSet_isVanKampen_cofan hc
  have : Mono (c.inj a) := mono_of_cofan_isVanKampen hvk ⟨a⟩
  let eβ := equivShrink.{u + 1} {b : α // b ≠ a}
  let ι' : Type (u + 1) := ι ⊕ Shrink.{u + 1} {b : α // b ≠ a}
  let Y' : ι' → CondensedSet.{u} := fun j ↦ match j with
    | Sum.inl i => Y i | Sum.inr b => A (eβ.symm b).1
  let π' : (j : ι') → Y' j ⟶ c.pt := fun j ↦ match j with
    | Sum.inl i => π i ≫ c.inj a | Sum.inr b => c.inj (eβ.symm b).1
  have hepi_π : Epi (Sigma.desc π) := inferInstance
  have hepi_π' : Epi (Sigma.desc π') := ⟨fun {Z} u v h ↦ hc.hom_ext fun ⟨b⟩ ↦ by
    change c.inj b ≫ u = c.inj b ≫ v
    by_cases hba : b = a
    · subst hba; rw [← cancel_epi (Sigma.desc π)]
      refine Sigma.hom_ext _ _ fun i ↦ ?_
      have hi := Sigma.ι Y' (Sum.inl i) ≫= h
      rw [← Category.assoc, Sigma.ι_comp_desc] at hi; simpa [Y', π', Category.assoc] using hi
    · have hb := Sigma.ι Y' (Sum.inr (eβ ⟨b, hba⟩)) ≫= h
      simp only [Y', π', Sigma.ι_comp_desc_assoc] at hb
      exact (show ∀ {x : {b : α // b ≠ a}}, x.1 = b → c.inj x.1 ≫ u = c.inj x.1 ≫ v →
        c.inj b ≫ u = c.inj b ≫ v by rintro ⟨x, _⟩ rfl; exact id)
        (congrArg Subtype.val (eβ.symm_apply_apply ⟨b, hba⟩)) hb⟩
  obtain ⟨s, hs⟩ := (TauCeti.Topos.isQuasicompact_iff c.pt).mp hc_qc Y' π'
    ((condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc Y' π').mpr hepi_π')
  have hpb := condensedSet_effectiveEpiFamily_pullback_fst (c.inj a) (fun j : s ↦ π' j)
  let s₀ : Finset ι := s.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  refine ⟨s₀, (condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc _ _).mpr ?_⟩
  let ψ : (∐ fun j : s ↦ pullback (c.inj a) (π' j)) ⟶ ∐ (fun i : s₀ ↦ Y i) :=
    Sigma.desc fun j ↦ match hj : j.1 with
      | Sum.inl i => pullback.snd (c.inj a) (π' (Sum.inl i)) ≫
          Sigma.ι (fun k : s₀ ↦ Y k) ⟨i, Finset.mem_preimage.mpr (hj ▸ j.2)⟩
      | Sum.inr b => ((isPullback_initial_to_of_cofan_isVanKampen hvk ⟨a⟩ ⟨(eβ.symm b).1⟩
          (by simpa using (eβ.symm b).2.symm)).isoIsPullback _ _
          (IsPullback.of_hasPullback (c.inj a) (π' (Sum.inr b)))).inv ≫ initial.to _
  have hfac : ψ ≫ Sigma.desc (fun i : s₀ ↦ π i) =
      Sigma.desc (fun j : s ↦ pullback.fst (c.inj a) (π' j)) := Sigma.hom_ext _ _ fun ⟨j, hj⟩ ↦ by
    simp only [ψ, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    cases j with
    | inl i =>
        rw [← cancel_mono (c.inj a)]; simp only [Category.assoc, Sigma.ι_comp_desc_assoc]
        exact (pullback.condition (f := c.inj a) (g := π' (Sum.inl i))).symm
    | inr b =>
        exact (IsInitial.ofIso initialIsInitial
          ((isPullback_initial_to_of_cofan_isVanKampen hvk ⟨a⟩ ⟨(eβ.symm b).1⟩
            (by simpa using (eβ.symm b).2.symm)).isoIsPullback _ _
            (IsPullback.of_hasPullback (c.inj a) (c.inj (eβ.symm b).1)))).hom_ext _ _
  have hepi_fst : Epi (Sigma.desc (fun j : s ↦ pullback.fst (c.inj a) (π' j))) := inferInstance
  rw [← hfac] at hepi_fst; exact epi_of_epi ψ _

/-- Finite coproducts of quasi-separated condensed sets are quasi-separated. -/
theorem isQuasiSeparatedCondensed_sigma {α : Type w} [Finite α] [Small.{u + 1} α]
    {X : α → CondensedSet.{u}} (hX : ∀ a, IsQuasiSeparatedCondensed (X a)) :
    IsQuasiSeparatedCondensed (∐ X) := by
  rw [isQuasiSeparatedCondensed_iff, TauCeti.Topos.isQuasiseparated_iff]
  intro A B W f g fst snd hp hA hB
  have hu := condensedSet_isUniversal_cofan (coproductIsCoproduct X)
  let W_part (a : α) := pullback (pullback.snd f (Sigma.ι X a)) (pullback.snd g (Sigma.ι X a))
  have hW_qc (a : α) : IsQuasiCompactCondensed (W_part a) :=
    isQuasiCompactCondensed_pullback _ _
      (isQuasiCompactCondensed_of_cofan_summand (universalCofan_pullback_fst_isColimit f).some hA a)
      (isQuasiCompactCondensed_of_cofan_summand (universalCofan_pullback_fst_isColimit g).some hB a)
      (hX a)
  let injW (a : α) : W_part a ⟶ W :=
    hp.lift (pullback.fst _ _ ≫ pullback.fst f (Sigma.ι X a))
      (pullback.snd _ _ ≫ pullback.fst g (Sigma.ι X a)) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, ← pullback.condition, ← Category.assoc])
  let sndW (a : α) : W_part a ⟶ X a := pullback.fst _ _ ≫ pullback.snd f (Sigma.ι X a)
  have hW_pb (a : α) : IsPullback (injW a) (sndW a) (fst ≫ f) (Sigma.ι X a) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk (injW a) (sndW a) (by
      rw [Category.assoc, ← Category.assoc (injW a), hp.lift_fst, Category.assoc,
        pullback.condition, ← Category.assoc])) fun s ↦ ?_)
    let lA : s.pt ⟶ pullback f (Sigma.ι X a) :=
      pullback.lift (s.fst ≫ fst) s.snd (by rw [Category.assoc]; exact s.condition)
    let lB : s.pt ⟶ pullback g (Sigma.ι X a) := pullback.lift (s.fst ≫ snd) s.snd
      (by rw [Category.assoc, ← hp.w, ← Category.assoc]; exact s.condition)
    let lW : s.pt ⟶ W_part a := pullback.lift lA lB (by simp [lA, lB])
    refine ⟨lW, by apply hp.hom_ext <;> simp [lW, lA, lB, injW], by simp [lW, lA, sndW],
      fun {m} hm₁ hm₂ ↦ ?_⟩
    let m' : s.pt ⟶ W_part a := m; change m' = lW
    apply pullback.hom_ext <;> apply pullback.hom_ext
    · simpa [m', injW, lW, lA] using hm₁ =≫ fst
    · simpa [m', sndW, lW, lA] using hm₂
    · simpa [m', injW, lW, lB] using hm₁ =≫ snd
    · simpa [m', sndW, lW, lB, pullback.condition] using hm₂
  let cW : Cofan W_part := Cofan.mk W injW
  have hcW : IsColimit cW := (hu.nonempty_isColimit_of_isPullback_left (Sigma.ι X) (𝟙 _) (fst ≫ f)
    injW sndW hW_pb (IsPullback.of_id_fst (f := fst ≫ f)) cW (Iso.refl W)
    (he₂ := fun a ↦ (hW_pb a).w)).some
  exact isQuasiCompactCondensed_of_iso ((coproductIsCoproduct W_part).coconePointUniqueUpToIso hcW)
    (isQuasiCompactCondensed_sigma hW_qc)

/-- Binary coproducts of quasi-separated condensed sets are quasi-separated. -/
theorem isQuasiSeparatedCondensed_coprod {X Y : CondensedSet.{u}}
    (hX : IsQuasiSeparatedCondensed X) (hY : IsQuasiSeparatedCondensed Y) :
    IsQuasiSeparatedCondensed (X ⨿ Y) :=
  isQuasiSeparatedCondensed_of_iso (coprodIsoSigmaBool X Y).symm
    (isQuasiSeparatedCondensed_sigma (Bool.rec hY hX))

/-- Finite coproducts of qcqs condensed sets are qcqs. -/
theorem isQcqsCondensed_sigma {α : Type w} [Finite α] [Small.{u + 1} α]
    {X : α → CondensedSet.{u}} (hX : ∀ a, IsQcqsCondensed (X a)) : IsQcqsCondensed (∐ X) :=
  ⟨isQuasiCompactCondensed_sigma (fun a ↦ (hX a).1),
   isQuasiSeparatedCondensed_sigma (fun a ↦ (hX a).2)⟩

/-- Binary coproducts of qcqs condensed sets are qcqs. -/
theorem isQcqsCondensed_coprod {X Y : CondensedSet.{u}}
    (hX : IsQcqsCondensed X) (hY : IsQcqsCondensed Y) : IsQcqsCondensed (X ⨿ Y) :=
  ⟨isQuasiCompactCondensed_coprod hX.1 hY.1, isQuasiSeparatedCondensed_coprod hX.2 hY.2⟩

end ClosureProperties

section ClosedQuotientAndCompHausEquiv

/-- The quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff. -/
theorem t2Space_quotient_of_isClosed_rel {S : Type w} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (r : Setoid S) (hr : IsClosed {p : S × S | r.r p.1 p.2}) :
    T2Space (Quotient r) := by
  let q : S → Quotient r := Quotient.mk r
  have hq_closed : IsClosedMap q := fun C hC ↦ by
    rw [← isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage]
    have heq : q ⁻¹' (q '' C) = Prod.snd '' ({p : S × S | r.r p.1 p.2} ∩ C ×ˢ Set.univ) := by
      ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨(y, x), ⟨Quotient.exact hyx, hy, trivial⟩, rfl⟩,
        fun ⟨p, ⟨hp, hpc, _⟩, h⟩ ↦ h ▸ ⟨p.1, hpc, Quotient.sound hp⟩⟩
    exact heq ▸ ((hr.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed
  have instT1 : T1Space (Quotient r) := ⟨fun a ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    rw [← isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage]
    have heq : q ⁻¹' {q x} = (fun y ↦ (x, y)) ⁻¹' {p : S × S | r.r p.1 p.2} := by
      ext y; exact ⟨fun hy ↦ r.symm (Quotient.exact hy), fun h ↦ Quotient.sound (r.symm h)⟩
    exact heq ▸ hr.preimage (continuous_const.prodMk continuous_id)⟩
  have instNorm : NormalSpace (Quotient r) := ⟨fun A₁ A₂ hA₁ hA₂ hdisj ↦ by
    obtain ⟨U₁, U₂, hU₁, hU₂, hs₁, hs₂, hUd⟩ :=
      normal_separation (hA₁.preimage continuous_quotient_mk')
        (hA₂.preimage continuous_quotient_mk') (hdisj.preimage q)
    refine ⟨(q '' U₁ᶜ)ᶜ, (q '' U₂ᶜ)ᶜ, (hq_closed _ hU₁.isClosed_compl).isOpen_compl,
      (hq_closed _ hU₂.isClosed_compl).isOpen_compl,
      by rintro _ hz ⟨x, hx, rfl⟩; exact hx (hs₁ hz),
      by rintro _ hz ⟨x, hx, rfl⟩; exact hx (hs₂ hz),
      Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        exact Set.disjoint_left.mp hUd (by by_contra hx; exact hz₁ ⟨x, hx, rfl⟩)
          (by by_contra hx; exact hz₂ ⟨x, hx, rfl⟩)⟩⟩
  have : T4Space (Quotient r) := @instT4SpaceOfT1SpaceOfNormalSpace _ _ instT1 instNorm
  exact inferInstance

/-- Compact Hausdorff quotient of `S : CompHaus.{u}` by a closed equivalence relation `r`. -/
@[expose] def compHausQuotientOfClosedRel (S : CompHaus.{u}) (r : Setoid S)
    (hr : IsClosed {p : S × S | r.r p.1 p.2}) : CompHaus.{u} :=
  have : T2Space (Quotient r) := t2Space_quotient_of_isClosed_rel r hr; CompHaus.of (Quotient r)

/-- Canonical quotient morphism `S ⟶ compHausQuotientOfClosedRel S r hr` in `CompHaus.{u}`. -/
@[expose] def compHausQuotientMk (S : CompHaus.{u}) (r : Setoid S)
    (hr : IsClosed {p : S × S | r.r p.1 p.2}) : S ⟶ compHausQuotientOfClosedRel S r hr :=
  have : T2Space (Quotient r) := t2Space_quotient_of_isClosed_rel r hr
  ConcreteCategory.ofHom ⟨Quotient.mk r, continuous_quotient_mk'⟩

/-- Pointwise evaluation of `compHausQuotientMk`. -/
@[simp] theorem compHausQuotientMk_apply (S : CompHaus.{u}) (r : Setoid S)
    (hr : IsClosed {p : S × S | r.r p.1 p.2}) (x : S) :
    compHausQuotientMk S r hr x = Quotient.mk r x := rfl

/-- The quotient morphism `compHausQuotientMk` is surjective in `CompHaus.{u}`. -/
theorem compHausQuotientMk_surjective (S : CompHaus.{u}) (r : Setoid S)
    (hr : IsClosed {p : S × S | r.r p.1 p.2}) :
    Function.Surjective (compHausQuotientMk S r hr) := Quotient.mk_surjective

/-- If `(d₀, d₁) : T ⟶ S` generates a closed equivalence relation `r`, then `compHausQuotientMk`
is a coequalizer of `(d₀, d₁)` in `CompHaus.{u}`. -/
theorem isColimit_cofork_compHausQuotient {S T : CompHaus.{u}} (r : Setoid S)
    (hr : IsClosed {p : S × S | r.r p.1 p.2}) (d₀ d₁ : T ⟶ S)
    (hr_iff : ∀ x y : S, r.r x y ↔ ∃ t : T, d₀ t = x ∧ d₁ t = y) :
    Nonempty (IsColimit (Cofork.ofπ (f := d₀) (g := d₁) (compHausQuotientMk S r hr) (by
      ext t; exact Quotient.sound ((hr_iff (d₀ t) (d₁ t)).mpr ⟨t, rfl, rfl⟩)))) := by
  refine ⟨Cofork.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)⟩
  · have : T2Space (Quotient r) := t2Space_quotient_of_isClosed_rel r hr
    refine ConcreteCategory.ofHom ⟨Quotient.lift s.π (fun x y hxy ↦ ?_),
      s.π.hom.hom.continuous.quotient_lift _⟩
    obtain ⟨t, rfl, rfl⟩ := (hr_iff x y).mp hxy; exact ConcreteCategory.congr_hom s.condition t
  · ext _; rfl
  · ext a; obtain ⟨x, rfl⟩ := Quotient.exists_rep a; exact ConcreteCategory.congr_hom hm x

/-- If `(d₀, d₁) : T ⟶ S` generates a closed equivalence relation `r`, then
`compHausToCondensed.map (compHausQuotientMk S r hr)` is a coequalizer in `CondensedSet.{u}`. -/
theorem isColimit_cofork_compHausToCondensed_quotient {S T : CompHaus.{u}} (r : Setoid S)
    (hr : IsClosed {p : S × S | r.r p.1 p.2}) (d₀ d₁ : T ⟶ S)
    (hr_iff : ∀ x y : S, r.r x y ↔ ∃ t : T, d₀ t = x ∧ d₁ t = y) :
    Nonempty (IsColimit (Cofork.ofπ (f := compHausToCondensed.map d₀)
      (g := compHausToCondensed.map d₁)
      (compHausToCondensed.map (compHausQuotientMk S r hr)) (by
        rw [← compHausToCondensed.map_comp, ← compHausToCondensed.map_comp]
        exact congrArg compHausToCondensed.map (by
          ext t; exact Quotient.sound ((hr_iff (d₀ t) (d₁ t)).mpr ⟨t, rfl, rfl⟩))))) := by
  let q := compHausQuotientMk S r hr
  have : Epi q := (CompHaus.epi_iff_surjective q).mpr (compHausQuotientMk_surjective S r hr)
  have : Epi (compHausToCondensed.map q) := Functor.map_epi compHausToCondensed q
  have : IsRegularEpi (compHausToCondensed.map q) := IsRegularEpiCategory.regularEpiOfEpi _
  have hco_kp : IsColimit (Cofork.ofπ (compHausToCondensed.map q)
      (pullback.condition (f := compHausToCondensed.map q) (g := compHausToCondensed.map q))) :=
    (isExactFork_of_isRegularEpi_of_isKernelPair
      (IsKernelPair.of_hasPullback (compHausToCondensed.map q))).isCoequalizer.some
  let u : T ⟶ pullback q q :=
    pullback.lift d₀ d₁ (by ext t; exact Quotient.sound ((hr_iff _ _).mpr ⟨t, rfl, rfl⟩))
  have : Epi u := (CompHaus.epi_iff_surjective u).mpr fun z ↦ by
    obtain ⟨t, htx, hty⟩ := (hr_iff (pullback.fst q q z) (pullback.snd q q z)).mp
      (Quotient.exact (ConcreteCategory.congr_hom (pullback.condition (f := q) (g := q)) z))
    let P := CompHaus.of PUnit.{u + 1}
    exact ⟨t, ConcreteCategory.congr_hom (pullback.hom_ext
      (by ext _; exact (ConcreteCategory.congr_hom (pullback.lift_fst d₀ d₁ _) t).trans htx)
      (by ext _; exact (ConcreteCategory.congr_hom (pullback.lift_snd d₀ d₁ _) t).trans hty) :
      P.const (u t) = P.const z) PUnit.unit⟩
  let p_kp : T.toCondensed ⟶
      pullback (compHausToCondensed.map q) (compHausToCondensed.map q) :=
    compHausToCondensed.map u ≫ (PreservesPullback.iso compHausToCondensed q q).hom
  have hp_epi : Epi p_kp := epi_comp _ _
  have hp_fst : p_kp ≫ pullback.fst _ _ = compHausToCondensed.map d₀ := by
    simp only [p_kp, Category.assoc, PreservesPullback.iso_hom_fst,
      ← compHausToCondensed.map_comp, u, pullback.lift_fst]
  have hp_snd : p_kp ≫ pullback.snd _ _ = compHausToCondensed.map d₁ := by
    simp only [p_kp, Category.assoc, PreservesPullback.iso_hom_snd,
      ← compHausToCondensed.map_comp, u, pullback.lift_snd]
  exact ⟨Cofork.IsColimit.mk _ (fun s ↦ hco_kp.desc (Cofork.ofπ s.π (by
      rw [← cancel_epi p_kp, ← Category.assoc, ← Category.assoc, hp_fst, hp_snd]
      exact s.condition)))
    (fun s ↦ hco_kp.fac (Cofork.ofπ s.π _) WalkingParallelPair.one) (fun s m hm ↦ by
      rw [← cancel_epi (compHausToCondensed.map q)]
      exact hm.trans (hco_kp.fac (Cofork.ofπ s.π _) WalkingParallelPair.one).symm)⟩

private theorem exists_const_lift_of_epi {T : CompHaus.{u}} {Y : CondensedSet.{u}}
    (p : T.toCondensed ⟶ Y) [hp : Epi p] (l : (CompHaus.of PUnit.{u + 1}).toCondensed ⟶ Y) :
    ∃ t : T, compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const t) ≫ p = l := by
  let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  obtain ⟨t_el, ht_el⟩ := ((CondensedSet.epi_iff_surjective_on_stonean p).mp hp
    (Stonean.of PUnit.{u + 1})) (condensedHomEquiv P Y l)
  let t_el' : T.toCondensed.obj.obj (op P) := t_el
  let t_hom : P ⟶ T :=
    compHausToCondensed.preimage ((condensedHomEquiv P T.toCondensed).symm t_el')
  have ht_map : compHausToCondensed.map t_hom ≫ p = l := by
    rw [compHausToCondensed.map_preimage]
    exact (condensedHomEquiv P Y).injective ((condensedHomEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ t_el')).trans ht_el))
  exact ⟨t_hom PUnit.unit, by
    rw [show P.const (t_hom PUnit.unit) = t_hom from by ext _; rfl]; exact ht_map⟩

private theorem compHausToCondensed_iso_of_epi_of_pullbackQc {S : CompHaus.{u}}
    {X : CondensedSet.{u}} (π : S.toCondensed ⟶ X) [Epi π]
    (hdiag : IsQuasiCompactCondensed (pullback π π)) :
    ∃ K : CompHaus.{u}, Nonempty (K.toCondensed ≅ X) := by
  obtain ⟨T, p, hp⟩ := (isQuasiCompactCondensed_compHausSurjection_iff (pullback π π)).mp hdiag
  let d₀₀ := compHausToCondensed.preimage (p ≫ pullback.fst π π)
  let d₁₀ := compHausToCondensed.preimage (p ≫ pullback.snd π π)
  have hd₀ : compHausToCondensed.map d₀₀ = p ≫ pullback.fst π π :=
    compHausToCondensed.map_preimage _
  have hd₁ : compHausToCondensed.map d₁₀ = p ≫ pullback.snd π π :=
    compHausToCondensed.map_preimage _
  let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  let π_pt : S → X.obj.obj (op P) := fun x ↦
    π.hom.app (op P) (⟨P.const x⟩ : S.toCondensed.obj.obj (op P))
  let r : Setoid S := Setoid.ker π_pt
  have hr_iff : ∀ x y : S, r.r x y ↔ ∃ t : T, d₀₀ t = x ∧ d₁₀ t = y := fun x y ↦ by
    constructor
    · intro hxy
      have hconst : compHausToCondensed.map (P.const x) ≫ π =
          compHausToCondensed.map (P.const y) ≫ π := (condensedHomEquiv P X).injective
        (by simpa [condensedHomEquiv_comp, condensedHomEquiv_map] using hxy)
      obtain ⟨t, ht⟩ := exists_const_lift_of_epi p (pullback.lift
        (compHausToCondensed.map (P.const x)) (compHausToCondensed.map (P.const y)) hconst)
      have h1 : compHausToCondensed.map (P.const t ≫ d₀₀) =
          compHausToCondensed.map (P.const x) := by
        rw [compHausToCondensed.map_comp, hd₀, ← Category.assoc, ht, pullback.lift_fst]
      have h2 : compHausToCondensed.map (P.const t ≫ d₁₀) =
          compHausToCondensed.map (P.const y) := by
        rw [compHausToCondensed.map_comp, hd₁, ← Category.assoc, ht, pullback.lift_snd]
      exact ⟨t, ConcreteCategory.congr_hom (compHausToCondensed.map_injective h1) PUnit.unit,
        ConcreteCategory.congr_hom (compHausToCondensed.map_injective h2) PUnit.unit⟩
    · rintro ⟨t, rfl, rfl⟩
      have heq' := congrArg (condensedHomEquiv P X) (show
          compHausToCondensed.map (P.const t ≫ d₀₀) ≫ π =
          compHausToCondensed.map (P.const t ≫ d₁₀) ≫ π by
        rw [compHausToCondensed.map_comp, compHausToCondensed.map_comp, hd₀, hd₁, Category.assoc,
          Category.assoc, Category.assoc, Category.assoc, pullback.condition])
      rw [condensedHomEquiv_comp, condensedHomEquiv_comp, condensedHomEquiv_map,
        condensedHomEquiv_map] at heq'
      simpa [π_pt, CompHausLike.const_comp] using heq'
  have hr_closed : IsClosed {q : S × S | r.r q.1 q.2} := by
    have heq : {q : S × S | r.r q.1 q.2} = Set.range (fun t : T ↦ (d₀₀ t, d₁₀ t)) := by
      ext ⟨x, y⟩; simpa [Set.mem_ofPred_eq, Set.mem_range, Prod.ext_iff] using hr_iff x y
    exact heq ▸ (isCompact_range (d₀₀.hom.hom.continuous.prodMk d₁₀.hom.hom.continuous)).isClosed
  obtain ⟨hcK⟩ := isColimit_cofork_compHausToCondensed_quotient r hr_closed d₀₀ d₁₀ hr_iff
  have : IsRegularEpi π := IsRegularEpiCategory.regularEpiOfEpi π
  have hco_π : IsColimit (Cofork.ofπ π (pullback.condition (f := π) (g := π))) :=
    (isExactFork_of_isRegularEpi_of_isKernelPair (IsKernelPair.of_hasPullback π)).isCoequalizer.some
  have hw_π : compHausToCondensed.map d₀₀ ≫ π = compHausToCondensed.map d₁₀ ≫ π := by
    rw [hd₀, hd₁, Category.assoc, Category.assoc, pullback.condition]
  have hcX : IsColimit (Cofork.ofπ π hw_π) :=
    Cofork.IsColimit.mk _ (fun s ↦ hco_π.desc (Cofork.ofπ s.π (by
      rw [← cancel_epi p, ← Category.assoc, ← Category.assoc, ← hd₀, ← hd₁]; exact s.condition)))
      (fun s ↦ hco_π.fac (Cofork.ofπ s.π _) WalkingParallelPair.one) (fun s m hm ↦ by
        rw [← cancel_epi π]
        exact hm.trans (hco_π.fac (Cofork.ofπ s.π _) WalkingParallelPair.one).symm)
  exact ⟨compHausQuotientOfClosedRel S r hr_closed, ⟨hcK.coconePointUniqueUpToIso hcX⟩⟩

/-- For an epimorphism `π : S.toCondensed ⟶ X` from `S : Profinite.{u}`, `X` is quasi-separated
iff `pullback π π` is quasi-compact. -/
theorem isQuasiSeparatedCondensed_diagonalQc_iff_of_epi {X : CondensedSet.{u}}
    {S : Profinite.{u}} (π : S.toCondensed ⟶ X) [Epi π] :
    IsQuasiSeparatedCondensed X ↔ IsQuasiCompactCondensed (pullback π π) := by
  refine ⟨fun hX ↦ (isQuasiSeparatedCondensed_pullbackQc_iff X).mp hX S S π π, fun hdiag ↦ ?_⟩
  let π₀ : (profiniteToCompHaus.obj S).toCondensed ⟶ X := π; have : Epi π₀ := ‹_›
  obtain ⟨K, ⟨e⟩⟩ := compHausToCondensed_iso_of_epi_of_pullbackQc π₀ hdiag
  exact isQuasiSeparatedCondensed_of_iso e (isQuasiSeparatedCondensed_of_compHaus K)

/-- Every qcqs condensed set is isomorphic to `K.toCondensed` for some `K : CompHaus.{u}`. -/
theorem compHausToCondensed_essSurj_of_isQcqsCondensed (X : CondensedSet.{u})
    (hX : IsQcqsCondensed X) : ∃ K : CompHaus.{u}, Nonempty (K.toCondensed ≅ X) := by
  obtain ⟨S, π, hπ⟩ := (isQuasiCompactCondensed_compHausSurjection_iff X).mp hX.1
  have : Epi π := hπ
  exact compHausToCondensed_iso_of_epi_of_pullbackQc π (isQuasiCompactCondensed_pullback π π
    (isQuasiCompactCondensed_of_compHaus S) (isQuasiCompactCondensed_of_compHaus S) hX.2)

/-- The inclusion functor from `CompHaus.{u}` into the full subcategory of qcqs condensed sets. -/
@[expose] noncomputable def compHausToQcqsCondensed :
    CompHaus.{u} ⥤ ObjectProperty.FullSubcategory IsQcqsCondensed :=
  ObjectProperty.lift IsQcqsCondensed compHausToCondensed isQcqsCondensed_of_compHaus

/-- Object action of `compHausToQcqsCondensed`. -/
@[simp] theorem compHausToQcqsCondensed_obj (K : CompHaus.{u}) :
    (compHausToQcqsCondensed.obj K).obj = K.toCondensed := rfl

/-- Morphism action of `compHausToQcqsCondensed`. -/
@[simp] theorem compHausToQcqsCondensed_map {K L : CompHaus.{u}} (f : K ⟶ L) :
    (compHausToQcqsCondensed.map f).hom = compHausToCondensed.map f := rfl

private instance : compHausToQcqsCondensed.{u}.Full :=
  inferInstanceAs (ObjectProperty.lift IsQcqsCondensed compHausToCondensed _).Full

private instance : compHausToQcqsCondensed.{u}.Faithful :=
  inferInstanceAs (ObjectProperty.lift IsQcqsCondensed compHausToCondensed _).Faithful

private instance : compHausToQcqsCondensed.{u}.EssSurj where
  mem_essImage Y :=
    let ⟨K, ⟨e⟩⟩ := compHausToCondensed_essSurj_of_isQcqsCondensed Y.obj Y.property
    ⟨K, ⟨ObjectProperty.isoMk IsQcqsCondensed e⟩⟩

/-- **Compact Hausdorff equivalence with qcqs condensed sets**: the restricted Yoneda functor
`compHausToQcqsCondensed : CompHaus.{u} ⥤ ObjectProperty.FullSubcategory IsQcqsCondensed` is an
equivalence of categories. -/
theorem compactHausdorff_yonedaQcqs_equivalence :
    compHausToQcqsCondensed.{u}.IsEquivalence :=
  Functor.IsEquivalence.mk (F := compHausToQcqsCondensed.{u})

/-- Explicit categorical equivalence `CompHaus.{u} ≌ ObjectProperty.FullSubcategory IsQcqsCondensed`
induced by the restricted Yoneda functor `compHausToQcqsCondensed`. -/
@[expose] noncomputable def compHausYonedaQcqsEquivalence :
    CompHaus.{u} ≌ ObjectProperty.FullSubcategory IsQcqsCondensed :=
  have : compHausToQcqsCondensed.{u}.IsEquivalence := compactHausdorff_yonedaQcqs_equivalence
  compHausToQcqsCondensed.asEquivalence

/-- Functor component of `compHausYonedaQcqsEquivalence`. -/
@[simp] theorem compHausYonedaQcqsEquivalence_functor :
    compHausYonedaQcqsEquivalence.{u}.functor = compHausToQcqsCondensed.{u} := rfl

/-- Underlying condensed set of `compHausYonedaQcqsEquivalence.functor.obj K`. -/
@[simp] theorem compHausYonedaQcqsEquivalence_functor_obj (K : CompHaus.{u}) :
    (compHausYonedaQcqsEquivalence.functor.obj K).obj = K.toCondensed := rfl

/-- Underlying condensed morphism of `compHausYonedaQcqsEquivalence.functor.map f`. -/
@[simp] theorem compHausYonedaQcqsEquivalence_functor_map {K L : CompHaus.{u}} (f : K ⟶ L) :
    (compHausYonedaQcqsEquivalence.functor.map f).hom = compHausToCondensed.map f := rfl

end ClosedQuotientAndCompHausEquiv

section WeakHausdorffAndSequentialColimits

private noncomputable def compHausToCondensedIsoTopCat (K : CompHaus.{u}) :
    K.toCondensed ≅ topCatToCondensedSet.obj (TopCat.of (ULift.{u + 1} K)) where
  hom := ⟨{
    app := fun L ↦ TypeCat.ofHom fun u ↦
      let u' : L.unop ⟶ K := u.down
      (⟨fun x ↦ ⟨u' x⟩, continuous_uliftUp.comp u'.hom.hom.continuous⟩ : C(L.unop, ULift.{u + 1} K))
    naturality := fun _ _ _ ↦ rfl }⟩
  inv := ⟨{
    app := fun L ↦ TypeCat.ofHom fun φ ↦
      let φ' : C(L.unop, ULift.{u + 1} K) := φ
      (⟨ConcreteCategory.ofHom ⟨fun x ↦ (φ' x).down, continuous_uliftDown.comp φ'.continuous⟩⟩ :
        ULift.{u + 1} (L.unop ⟶ K))
    naturality := fun _ _ _ ↦ rfl }⟩
  hom_inv_id := InducedCategory.hom_ext <| by
    ext L u; exact ULift.ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  inv_hom_id := InducedCategory.hom_ext <| by
    ext L φ; exact ContinuousMap.ext fun _ ↦ rfl

private theorem topCatCondensedHomEquiv_comp_map {S K : CompHaus.{u}} (X : TopCat.{u + 1})
    (f : S ⟶ K) (h : K.toCondensed ⟶ topCatToCondensedSet.obj X) :
    condensedHomEquiv S (topCatToCondensedSet.obj X) (compHausToCondensed.map f ≫ h) =
      ((condensedHomEquiv K (topCatToCondensedSet.obj X) h : C(K, X)).comp f.hom.hom :
        C(S, X)) := by
  rw [condensedHomEquiv_comp, condensedHomEquiv_map]
  have hL : (⟨f⟩ : K.toCondensed.obj.obj (op S)) = K.toCondensed.obj.map f.op ⟨𝟙 K⟩ := by
    change (⟨f⟩ : K.toCondensed.obj.obj (op S)) = ⟨f ≫ 𝟙 K⟩; rw [Category.comp_id]
  rw [hL]; exact ConcreteCategory.congr_hom (h.hom.naturality f.op) ⟨𝟙 K⟩

/-- `topCatToCondensedSet.obj X` is quasi-separated iff equalizers of continuous maps from every
`K : CompHaus.{u}` into `X` are closed in `K`. -/
theorem isQuasiSeparatedCondensed_topCat_iff_isClosed_eq (X : TopCat.{u + 1}) :
    IsQuasiSeparatedCondensed (topCatToCondensedSet.obj X) ↔
      ∀ (K : CompHaus.{u}) (f g : C(K, X)), IsClosed {x : K | f x = g x} := by
  constructor
  · intro hX K f g
    let f' := (condensedHomEquiv K (topCatToCondensedSet.obj X)).symm f
    let g' := (condensedHomEquiv K (topCatToCondensedSet.obj X)).symm g
    let gf : K.toCondensed ⟶ K.toCondensed ⨯ topCatToCondensedSet.obj X := prod.lift (𝟙 _) f'
    let gg : K.toCondensed ⟶ K.toCondensed ⨯ topCatToCondensedSet.obj X := prod.lift (𝟙 _) g'
    obtain ⟨T, p, hp⟩ := (isQuasiCompactCondensed_compHausSurjection_iff _).mp
      (isQuasiCompactCondensed_pullback gf gg (isQuasiCompactCondensed_of_compHaus K)
        (isQuasiCompactCondensed_of_compHaus K)
        (isQuasiSeparatedCondensed_prod (isQuasiSeparatedCondensed_of_compHaus K) hX))
    let h : T ⟶ K := compHausToCondensed.preimage (p ≫ pullback.fst gf gg)
    have hh : compHausToCondensed.map h = p ≫ pullback.fst gf gg :=
      compHausToCondensed.map_preimage _
    have hfst_eq : pullback.fst gf gg = pullback.snd gf gg := by
      simpa [gf, gg] using pullback.condition (f := gf) (g := gg) =≫ prod.fst
    have hfg_pb : pullback.fst gf gg ≫ f' = pullback.fst gf gg ≫ g' := by
      simpa [gf, gg, hfst_eq] using pullback.condition (f := gf) (g := gg) =≫ prod.snd
    have heq : {x : K | f x = g x} = Set.range h := by
      ext x; constructor
      · intro hx
        let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
        have hconst : compHausToCondensed.map (P.const x) ≫ f' =
            compHausToCondensed.map (P.const x) ≫ g' := (condensedHomEquiv P _).injective (by
          rw [topCatCondensedHomEquiv_comp_map, topCatCondensedHomEquiv_comp_map]
          exact ContinuousMap.ext fun _ ↦ hx)
        obtain ⟨t, ht⟩ := exists_const_lift_of_epi p (pullback.lift
          (compHausToCondensed.map (P.const x)) (compHausToCondensed.map (P.const x))
          (by ext <;> simp [gf, gg, hconst]))
        have h1 : compHausToCondensed.map (P.const t ≫ h) =
            compHausToCondensed.map (P.const x) := by
          rw [compHausToCondensed.map_comp, hh, ← Category.assoc, ht, pullback.lift_fst]
        exact ⟨t, ConcreteCategory.congr_hom (compHausToCondensed.map_injective h1) PUnit.unit⟩
      · rintro ⟨t, rfl⟩
        have heq_c := congrArg (condensedHomEquiv T (topCatToCondensedSet.obj X))
          (show compHausToCondensed.map h ≫ f' = compHausToCondensed.map h ≫ g' by
            rw [hh, Category.assoc, hfg_pb, ← Category.assoc])
        rw [topCatCondensedHomEquiv_comp_map, topCatCondensedHomEquiv_comp_map,
          show condensedHomEquiv K _ f' = f from Equiv.apply_symm_apply _ f,
          show condensedHomEquiv K _ g' = g from Equiv.apply_symm_apply _ g] at heq_c
        exact congrArg (fun φ : C(T, X) ↦ φ t) heq_c
    exact heq ▸ (isCompact_range h.hom.hom.continuous).isClosed
  · intro hcls
    rw [isQuasiSeparatedCondensed_pullbackQc_iff]
    intro S T f g
    let S₀ := profiniteToCompHaus.obj S; let T₀ := profiniteToCompHaus.obj T
    let f' : S₀.toCondensed ⟶ topCatToCondensedSet.obj X := f
    let g' : T₀.toCondensed ⟶ topCatToCondensedSet.obj X := g
    let f₀ : C(S₀, X) := condensedHomEquiv S₀ _ f'; let g₀ : C(T₀, X) := condensedHomEquiv T₀ _ g'
    have : CompactSpace {p : S₀ × T₀ // f₀ p.1 = g₀ p.2} := isCompact_iff_compactSpace.mp
      (hcls (CompHaus.of (S₀ × T₀)) (f₀.comp ContinuousMap.fst)
        (g₀.comp ContinuousMap.snd)).isCompact
    let E := CompHaus.of {p : S₀ × T₀ // f₀ p.1 = g₀ p.2}
    let f₁ : TopCat.of (ULift.{u + 1} S₀) ⟶ X :=
      TopCat.ofHom ⟨fun x ↦ f₀ x.down, f₀.continuous.comp continuous_uliftDown⟩
    let g₁ : TopCat.of (ULift.{u + 1} T₀) ⟶ X :=
      TopCat.ofHom ⟨fun y ↦ g₀ y.down, g₀.continuous.comp continuous_uliftDown⟩
    have hf₁ : (compHausToCondensedIsoTopCat S₀).hom ≫ topCatToCondensedSet.map f₁ = f' :=
      (condensedHomEquiv S₀ _).injective (ContinuousMap.ext fun _ ↦ rfl)
    have hg₁ : (compHausToCondensedIsoTopCat T₀).hom ≫ topCatToCondensedSet.map g₁ = g' :=
      (condensedHomEquiv T₀ _).injective (ContinuousMap.ext fun _ ↦ rfl)
    have : PreservesLimitsOfSize.{0, 0} topCatToCondensedSet.{u} :=
      CondensedSet.topCatAdjunction.rightAdjoint_preservesLimits
    let e₂ : pullback ((compHausToCondensedIsoTopCat S₀).hom ≫ topCatToCondensedSet.map f₁)
        ((compHausToCondensedIsoTopCat T₀).hom ≫ topCatToCondensedSet.map g₁) ≅
        pullback (topCatToCondensedSet.map f₁) (topCatToCondensedSet.map g₁) :=
      { hom := pullback.map _ _ _ _ (compHausToCondensedIsoTopCat S₀).hom
          (compHausToCondensedIsoTopCat T₀).hom (𝟙 _) (by simp) (by simp)
        inv := pullback.map _ _ _ _ (compHausToCondensedIsoTopCat S₀).inv
          (compHausToCondensedIsoTopCat T₀).inv (𝟙 _) (by simp) (by simp)
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
    let e_homeo :
        (TopCat.of {p : ULift.{u + 1} S₀ × ULift.{u + 1} T₀ // f₁ p.1 = g₁ p.2} : Type _) ≃ₜ
        (TopCat.of (ULift.{u + 1} E) : Type _) :=
      { toFun := fun p ↦ ⟨⟨(p.1.1.down, p.1.2.down), p.2⟩⟩
        invFun := fun q ↦ ⟨(⟨q.down.1.1⟩, ⟨q.down.1.2⟩), q.down.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := Continuous.subtype_mk
          ((continuous_uliftUp.comp (continuous_fst.comp (continuous_subtype_val.comp
            continuous_uliftDown))).prodMk (continuous_uliftUp.comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_uliftDown)))) _ }
    exact isQuasiCompactCondensed_of_iso (pullback.congrHom hf₁.symm hg₁.symm ≪≫ e₂ ≪≫
        (PreservesPullback.iso topCatToCondensedSet f₁ g₁).symm ≪≫
        topCatToCondensedSet.mapIso (TopCat.pullbackIsoProdSubtype f₁ g₁ ≪≫
          TopCat.isoOfHomeo e_homeo) ≪≫ (compHausToCondensedIsoTopCat E).symm).symm
      (isQuasiCompactCondensed_of_compHaus E)

/-- Every `UWeakHausdorffSpace.{u}` space has a quasi-separated condensed set. -/
theorem isQuasiSeparatedCondensed_of_uWeakHausdorffSpace (X : TopCat.{u + 1})
    [UWeakHausdorffSpace.{u} X] : IsQuasiSeparatedCondensed (topCatToCondensedSet.obj X) :=
  (isQuasiSeparatedCondensed_topCat_iff_isClosed_eq X).mpr
    ((uWeakHausdorffSpace_withGeneratedByTopology_iff_isClosed_eq (Y := X)).mp inferInstance)

/-- For a `UCompactlyGeneratedSpace.{u}` space `X`, quasi-separatedness of
`topCatToCondensedSet.obj X` is equivalent to `UWeakHausdorffSpace.{u} X`. -/
theorem isQuasiSeparatedCondensed_topCat_iff_uWeakHausdorffSpace (X : TopCat.{u + 1})
    [UCompactlyGeneratedSpace.{u} X] :
    IsQuasiSeparatedCondensed (topCatToCondensedSet.obj X) ↔ UWeakHausdorffSpace.{u} X := by
  rw [isQuasiSeparatedCondensed_topCat_iff_isClosed_eq,
    isClosed_eq_forall_compHaus_iff_isKClosed_diagonal.{u},
    uWeakHausdorffSpace_iff_isKClosed_diagonal.{u}]

/-- In a sequential diagram with closed-embedding successor transitions, every `F.map (homOfLE hij)`
is a closed embedding. -/
theorem sequentialClosedExhaustion_map_isClosedEmbedding (F : ℕ ⥤ TopCat.{u + 1})
    (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ))) {i j : ℕ} (hij : i ≤ j) :
    IsClosedEmbedding (F.map (homOfLE hij)) := by
  induction j, hij using Nat.le_induction with
  | base => rw [show homOfLE (le_refl i) = 𝟙 i from rfl, F.map_id]; exact IsClosedEmbedding.id
  | succ k hik ih =>
      have hc : homOfLE (Nat.le_succ_of_le hik) = homOfLE hik ≫ homOfLE k.le_succ := rfl
      rw [hc, F.map_comp]; exact (hF k).comp ih

/-- Every colimit inclusion `c.ι.app k` of a sequential closed exhaustion is a closed embedding. -/
theorem sequentialClosedExhaustion_ι_isClosedEmbedding {F : ℕ ⥤ TopCat.{u + 1}}
    (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ))) {c : Cocone F}
    (hc : IsColimit c) (k : ℕ) : IsClosedEmbedding (c.ι.app k) :=
  TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ hF hc k

/-- In a sequential closed exhaustion of `T₁` spaces, every compact subset lies in one stage. -/
theorem sequentialClosedExhaustion_compact_subset_range {F : ℕ ⥤ TopCat.{u + 1}}
    [∀ n, T1Space (F.obj n)] (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ)))
    {c : Cocone F} (hc : IsColimit c) {K : Set c.pt} (hK : IsCompact K) :
    ∃ n, K ⊆ Set.range (c.ι.app n) :=
  TauCeti.TopCat.exists_subset_range_ι_of_isCompact
    (fun _ _ hij ↦ (sequentialClosedExhaustion_map_isClosedEmbedding F hF hij).injective) hc hK

/-- In a sequential closed exhaustion of `T₁` spaces, every map from `K : CompHaus.{u}` factors
through a single stage. -/
theorem sequentialClosedExhaustion_compHaus_factors {F : ℕ ⥤ TopCat.{u + 1}}
    [∀ n, T1Space (F.obj n)] (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ)))
    {c : Cocone F} (hc : IsColimit c) (K : CompHaus.{u}) (g : C(K, c.pt)) :
    ∃ n, ∃ g' : C(K, F.obj n), (c.ι.app n).hom.comp g' = g :=
  TauCeti.TopCat.exists_lift_of_compactSpace hc
    (fun n ↦ (sequentialClosedExhaustion_ι_isClosedEmbedding hF hc n).isEmbedding) g

/-- A sequential closed exhaustion of `UWeakHausdorffSpace.{u}` spaces is `UWeakHausdorffSpace`. -/
theorem sequentialClosedExhaustion_uWeakHausdorffSpace {F : ℕ ⥤ TopCat.{u + 1}}
    [∀ n, UWeakHausdorffSpace.{u} (F.obj n)]
    (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ))) {c : Cocone F}
    (hc : IsColimit c) : UWeakHausdorffSpace.{u} c.pt := by
  rw [uWeakHausdorffSpace_iff]; intro K g
  obtain ⟨n, g', hg'⟩ := sequentialClosedExhaustion_compHaus_factors hF hc K g
  rw [show Set.range g = c.ι.app n '' Set.range g' by
    rw [← hg', ContinuousMap.coe_comp, Set.range_comp]]
  exact (sequentialClosedExhaustion_ι_isClosedEmbedding hF hc n).isClosedMap _
    (UWeakHausdorffSpace.isClosed_range_of_continuous g'.continuous)

/-- A sequential closed exhaustion of `UCGWHSpace.{u}` spaces is `UCGWHSpace.{u}`. -/
theorem sequentialClosedExhaustion_uCGWHSpace {F : ℕ ⥤ TopCat.{u + 1}}
    [∀ n, UCGWHSpace.{u} (F.obj n)]
    (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ))) {c : Cocone F}
    (hc : IsColimit c) : UCGWHSpace.{u} c.pt :=
  @UCGWHSpace.instUCGWHSpaceOfCompactlyGeneratedOfWeakHausdorff _ _
    (TauCeti.TopCat.uCompactlyGeneratedSpace_of_isColimit hc)
    (sequentialClosedExhaustion_uWeakHausdorffSpace hF hc)

/-- A sequential closed exhaustion of `UWeakHausdorffSpace.{u}` spaces gives a quasi-separated
condensed set. -/
theorem sequentialClosedExhaustion_isQuasiSeparatedCondensed {F : ℕ ⥤ TopCat.{u + 1}}
    [∀ n, UWeakHausdorffSpace.{u} (F.obj n)]
    (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ))) {c : Cocone F}
    (hc : IsColimit c) : IsQuasiSeparatedCondensed (topCatToCondensedSet.obj c.pt) :=
  @isQuasiSeparatedCondensed_of_uWeakHausdorffSpace c.pt
    (sequentialClosedExhaustion_uWeakHausdorffSpace hF hc)

/-- `topCatToCondensedSet` preserves sequential colimits of `T₁` spaces along closed embeddings. -/
theorem sequentialClosedExhaustion_isColimit_condensed {F : ℕ ⥤ TopCat.{u + 1}}
    [∀ n, T1Space (F.obj n)] (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ)))
    {c : Cocone F} (hc : IsColimit c) :
    Nonempty (IsColimit (topCatToCondensedSet.mapCocone c)) := by
  let U := sheafToPresheaf (coherentTopology CompHaus.{u}) (Type (u + 1))
  have hc_pre : IsColimit (U.mapCocone (topCatToCondensedSet.mapCocone c)) := by
    refine evaluationJointlyReflectsColimits _ fun K ↦ Types.FilteredColimit.isColimitOf _ _
      (fun g ↦ let ⟨n, g', h⟩ := sequentialClosedExhaustion_compHaus_factors hF hc K.unop g
        ⟨n, g', h.symm⟩) (fun i j g₁ g₂ hij ↦ ?_)
    let g₁' : C(K.unop, F.obj i) := g₁; let g₂' : C(K.unop, F.obj j) := g₂
    refine ⟨max i j, homOfLE (le_max_left i j), homOfLE (le_max_right i j),
      ContinuousMap.ext fun x ↦
        (sequentialClosedExhaustion_ι_isClosedEmbedding hF hc (max i j)).injective ?_⟩
    exact ((ConcreteCategory.congr_hom (c.w (homOfLE (le_max_left i j))) (g₁' x)).trans
      (ContinuousMap.congr_fun hij x)).trans
      (ConcreteCategory.congr_hom (c.w (homOfLE (le_max_right i j))) (g₂' x)).symm
  exact ⟨IsColimit.mk (fun s ↦ ⟨hc_pre.desc (U.mapCocone s)⟩)
    (fun s n ↦ InducedCategory.hom_ext (hc_pre.fac (U.mapCocone s) n))
    (fun s m hm ↦ InducedCategory.hom_ext (hc_pre.uniq (U.mapCocone s) m.hom fun n ↦
      congrArg InducedCategory.Hom.hom (hm n)))⟩

/-- Non-vacuity witness: there exists a nontrivial qcqs condensed set with two distinct points. -/
theorem exists_nontrivial_qcqsCondensed :
    ∃ (X : CondensedSet.{u}), IsQcqsCondensed X ∧
      ∃ (x y : X.obj.obj (op (CompHaus.of PUnit.{u + 1}))), x ≠ y := by
  let B : CompHaus.{u} := CompHaus.of (ULift.{u} Bool)
  let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  refine ⟨B.toCondensed, isQcqsCondensed_of_compHaus B, ⟨P.const ⟨false⟩⟩, ⟨P.const ⟨true⟩⟩, fun h ↦
    Bool.false_ne_true (ULift.up.inj (ConcreteCategory.congr_hom (ULift.up.inj h) PUnit.unit))⟩

/-- Separation witness: the countable coproduct of point condensed sets is not quasi-compact. -/
theorem not_isQuasiCompactCondensed_coproduct_nat :
    ¬ IsQuasiCompactCondensed (∐ fun _ : ℕ ↦ (CompHaus.of PUnit.{u + 1}).toCondensed) := by
  classical
  intro hqc
  let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  let B : CompHaus.{u} := CompHaus.of (ULift.{u} Bool)
  let Y : ℕ → CondensedSet.{u} := fun _ ↦ P.toCondensed
  let Y' : ULift.{u + 1} ℕ → CondensedSet.{u} := fun _ ↦ P.toCondensed
  have heff : EffectiveEpiFamily Y' (fun n ↦ Sigma.ι Y n.down) :=
    (condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc Y' _).mpr
      ⟨fun {Z} u v h ↦ Sigma.hom_ext _ _ fun m ↦ by
        simpa only [← Category.assoc, Sigma.ι_comp_desc] using Sigma.ι Y' (ULift.up m) ≫= h⟩
  obtain ⟨s, hs⟩ := (TauCeti.Topos.isQuasicompact_iff (∐ Y)).mp hqc Y' _ heff
  have hepi_s := (condensedSet_effectiveEpiFamily_iff_epi_sigmaDesc _ _).mp hs
  let m : ℕ := (s.image ULift.down).sup id + 1
  have hm_notin : ULift.up m ∉ s := fun hm ↦ Nat.not_succ_le_self _
    (Finset.le_sup (f := id) (Finset.mem_image_of_mem ULift.down hm))
  let g₁ : (∐ Y) ⟶ B.toCondensed := Sigma.desc fun _ ↦ compHausToCondensed.map (P.const ⟨false⟩)
  let g₂ : (∐ Y) ⟶ B.toCondensed :=
    Sigma.desc fun n ↦ compHausToCondensed.map (P.const ⟨decide (ULift.up n ∉ s)⟩)
  have hm := Sigma.ι Y m ≫= (cancel_epi _).mp (show
    Sigma.desc (fun i : s ↦ Sigma.ι Y i.1.down) ≫ g₁ =
      Sigma.desc (fun i : s ↦ Sigma.ι Y i.1.down) ≫ g₂ from
    Sigma.hom_ext _ _ fun ⟨⟨n⟩, hi⟩ ↦ by simp [g₁, g₂, hi])
  simp only [g₁, g₂, Sigma.ι_comp_desc] at hm
  have hm0 : ULift.up false = ULift.up (decide (ULift.up m ∉ s)) :=
    ConcreteCategory.congr_hom (compHausToCondensed.map_injective hm) PUnit.unit
  simp only [hm_notin, not_false_eq_true, decide_true] at hm0
  exact Bool.false_ne_true (ULift.up.inj hm0)

/-- Concrete sequential closed exhaustion witness: `ULift.{u + 1} (Fin (n + 1))` yields a
`UCGWHSpace` colimit whose condensed set is quasi-separated but not quasi-compact. -/
private theorem exists_sequentialClosedExhaustion_cgwh_witness :
    ∃ (F : ℕ ⥤ TopCat.{u + 1}),
      (∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ))) ∧
      (∀ n : ℕ, UCGWHSpace.{u} (F.obj n)) ∧ UCGWHSpace.{u} (colimit F : TopCat.{u + 1}) ∧
      IsQuasiSeparatedCondensed (topCatToCondensedSet.obj (colimit F)) ∧
      ¬ IsQuasiCompactCondensed (topCatToCondensedSet.obj (colimit F)) := by
  let step : ∀ n : ℕ, TopCat.of (ULift.{u + 1} (Fin (n + 1))) ⟶
      TopCat.of (ULift.{u + 1} (Fin (n + 2))) := fun n ↦
    TopCat.ofHom ⟨fun x ↦ ⟨x.down.castSucc⟩, continuous_of_discreteTopology⟩
  have hstep : ∀ k : ℕ, IsClosedEmbedding (step k) := fun k ↦
    IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
      (fun _ _ h ↦ ULift.ext (Fin.castSucc_injective _ (congrArg ULift.down h)))
      (fun _ _ ↦ isClosed_discrete _)
  let F := Functor.ofSequence step
  have hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ)) := fun k ↦
    (Functor.ofSequence_map_homOfLE_succ step k).symm ▸ hstep k
  have hucgwh_stage : ∀ n : ℕ, UCGWHSpace.{u} (F.obj n) := fun n ↦
    (inferInstance : UCGWHSpace.{u} (ULift.{u + 1} (Fin (n + 1))))
  refine ⟨F, hF, hucgwh_stage, sequentialClosedExhaustion_uCGWHSpace hF (colimit.isColimit F),
    sequentialClosedExhaustion_isQuasiSeparatedCondensed hF (colimit.isColimit F), fun hqc ↦ ?_⟩
  obtain ⟨K, π, hπ⟩ := (isQuasiCompactCondensed_compHausSurjection_iff _).mp hqc
  let C : TopCat.{u + 1} := colimit F; let g : C(K, C) := condensedHomEquiv K _ π
  obtain ⟨n, g', hg'⟩ := sequentialClosedExhaustion_compHaus_factors hF (colimit.isColimit F) K g
  have hsurj_g : Function.Surjective g := fun y ↦ by
    let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
    let cy : (topCatToCondensedSet.obj C).obj.obj (op P) := ContinuousMap.const P y
    obtain ⟨k, hk⟩ := exists_const_lift_of_epi π ((condensedHomEquiv P _).symm cy)
    have hk' := congrArg (condensedHomEquiv P (topCatToCondensedSet.obj C)) hk
    rw [topCatCondensedHomEquiv_comp_map, Equiv.apply_symm_apply] at hk'
    exact ⟨k, congrArg (fun φ : C(P, C) ↦ φ PUnit.unit) hk'⟩
  obtain ⟨x, hx⟩ := hsurj_g ((colimit.ι F (n + 1)) ⟨Fin.last (n + 1)⟩)
  have hmem : (colimit.ι F (n + 1)) ⟨Fin.last (n + 1)⟩ = (colimit.ι F n) (g' x) := by
    rw [← hx, ← hg', ContinuousMap.coe_comp]; rfl
  obtain ⟨k, f₁, f₂, hfk⟩ := (Types.FilteredColimit.isColimit_eq_iff
    (F ⋙ CategoryTheory.forget TopCat.{u + 1})
    (isColimitOfPreserves (CategoryTheory.forget TopCat.{u + 1}) (colimit.isColimit F))).mp hmem
  have hval_le : ∀ {a b : ℕ} (hab : a ≤ b) (z : F.obj a),
      ((F.map (homOfLE hab)) z).down.1 = z.down.1 := by
    intro a b hab z
    induction b, hab using Nat.le_induction with
    | base => rw [show homOfLE (le_refl a) = 𝟙 a from rfl, F.map_id]; rfl
    | succ m ham ih =>
        have hc : homOfLE (Nat.le_succ_of_le ham) = homOfLE ham ≫ homOfLE m.le_succ := rfl
        rw [hc, F.map_comp, ConcreteCategory.comp_apply, Functor.ofSequence_map_homOfLE_succ]
        exact ih
  have h1 : ((F.map (homOfLE (leOfHom f₁))) (⟨Fin.last (n + 1)⟩ : F.obj (n + 1))).down.1 =
      ((F.map (homOfLE (leOfHom f₂))) (g' x)).down.1 := by
    have := congrArg (fun z : ULift.{u + 1} (Fin (k + 1)) ↦ z.down.1) hfk
    rwa [show f₁ = homOfLE (leOfHom f₁) from Subsingleton.elim _ _,
      show f₂ = homOfLE (leOfHom f₂) from Subsingleton.elim _ _] at this
  have hfin : n + 1 = (g' x).down.1 :=
    (hval_le (leOfHom f₁) (⟨Fin.last (n + 1)⟩ : F.obj (n + 1))).symm.trans
      (h1.trans (hval_le (leOfHom f₂) (g' x)))
  exact (Nat.ne_of_lt (g' x).down.isLt) hfin.symm

end WeakHausdorffAndSequentialColimits

end PaperLib.Condensed.ProfiniteLightQcqs
