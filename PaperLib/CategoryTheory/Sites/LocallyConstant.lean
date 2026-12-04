/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Sites.Giraud
public import Mathlib.CategoryTheory.Category.Preorder

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Types.Basic

/-!
# Locally Constant Objects Over a Site or Topos

This module defines locally constant objects in slice categories `Over B` (SGA 4 IX Déf. 2.0) as
objects trivialized on a jointly epimorphic covering family `{U j ⟶ B}` with fiber types `I j`
allowed to vary with `j`, establishes their pullback stability in any category with pullbacks,
universal coproducts, and pullback-stable epimorphisms (and in particular in any Giraud topos),
proves invariance under categorical equivalences (including canonical and restricted Yoneda sheaf
equivalences), shows that every object in `Type w` over `B` is locally constant, and exhibits a
non-locally-constant open subsheaf over the Sierpiński topos `Sheaf (⊥ : GrothendieckTopology Bool)
(Type 0)`.

## Main declarations

* `IsLocallyConstantOver`, `isLocallyConstantOver_iff`, `isLocallyConstantOver_const`,
  `isLocallyConstantOver_id`, `IsLocallyConstantOver.of_iso`,
  `IsLocallyConstantOver.pullback`, `IsLocallyConstantOver.pullback_of_giraud`,
  `isLocallyConstantOver_mapOver_iff_of_equivalence`,
  `isLocallyConstantOver_giraudCanonicalSheafEquiv_iff`,
  `isLocallyConstantOver_giraudRestrictedYonedaEquiv_iff`,
  `isLocallyConstantOver_prod_type`, `isLocallyConstantOver_type`,
  `sierpinskiTerminalSheaf`, `sierpinskiOpenSheaf`, `sierpinskiOpenHom`, and
  `not_isLocallyConstantOver_sierpinskiOpenSheaf`.
-/

public section

namespace PaperLib.CategoryTheory.Sites

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u u₁ u₂ v v₁ v₂ w

/-- An object `X` over `B` is locally constant if there exist an index type `J : Type w`, a
jointly epimorphic covering family `π : ∀ j, U j ⟶ B` (`Epi (Sigma.desc π)`), and a family of
fiber types `I : J → Type w` along which each pullback of `X` along `π j` is trivialized as
`∐ (_ : I j), U j` over `U j`. -/
def IsLocallyConstantOver {ℰ : Type u} [Category.{v} ℰ] [HasCoproducts.{w} ℰ]
    {B : ℰ} (X : Over B) : Prop :=
  ∃ (J : Type w) (U : J → ℰ) (π : ∀ j, U j ⟶ B) (_ : Epi (Sigma.desc π))
    (I : J → Type w) (q : ∀ j, (∐ fun _ : I j ↦ U j) ⟶ X.left),
    ∀ j, IsPullback (q j) (Sigma.desc fun _ : I j ↦ 𝟙 (U j)) X.hom (π j)

/-- Characterization of `IsLocallyConstantOver`. -/
theorem isLocallyConstantOver_iff {ℰ : Type u} [Category.{v} ℰ] [HasCoproducts.{w} ℰ]
    {B : ℰ} (X : Over B) :
    IsLocallyConstantOver X ↔
      ∃ (J : Type w) (U : J → ℰ) (π : ∀ j, U j ⟶ B) (_ : Epi (Sigma.desc π))
        (I : J → Type w) (q : ∀ j, (∐ fun _ : I j ↦ U j) ⟶ X.left),
        ∀ j, IsPullback (q j) (Sigma.desc fun _ : I j ↦ 𝟙 (U j)) X.hom (π j) :=
  Iff.rfl

/-- Every constant coproduct `∐ (_ : I), B` over `B` is locally constant over `B`. -/
@[simp]
theorem isLocallyConstantOver_const {ℰ : Type u} [Category.{v} ℰ] [HasCoproducts.{w} ℰ]
    (B : ℰ) (I : Type w) :
    IsLocallyConstantOver (Over.mk (Sigma.desc fun _ : I ↦ 𝟙 B)) := by
  have : IsSplitEpi (Sigma.desc fun _ : PUnit.{w + 1} ↦ 𝟙 B) :=
    ⟨⟨{ section_ := Sigma.ι (fun _ : PUnit.{w + 1} ↦ B) PUnit.unit, id := by simp }⟩⟩
  refine ⟨PUnit.{w + 1}, fun _ ↦ B, fun _ ↦ 𝟙 B, inferInstance, fun _ ↦ I, fun _ ↦ 𝟙 _,
    fun _ ↦ ?_⟩
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The identity arrow `𝟙 B` is locally constant over `B`. -/
@[simp]
theorem isLocallyConstantOver_id {ℰ : Type u} [Category.{v} ℰ] [HasCoproducts.{w} ℰ]
    (B : ℰ) :
    IsLocallyConstantOver (Over.mk (𝟙 B)) := by
  have : IsSplitEpi (Sigma.desc fun _ : PUnit.{w + 1} ↦ 𝟙 B) :=
    ⟨⟨{ section_ := Sigma.ι (fun _ : PUnit.{w + 1} ↦ B) PUnit.unit, id := by simp }⟩⟩
  have hIso : IsIso (Sigma.desc fun _ : PUnit.{w + 1} ↦ 𝟙 B) := by
    refine ⟨⟨Sigma.ι (fun _ : PUnit.{w + 1} ↦ B) PUnit.unit, ?_, ?_⟩⟩
    · apply Sigma.hom_ext
      rintro ⟨⟩
      simp
    · simp
  refine ⟨PUnit.{w + 1}, fun _ ↦ B, fun _ ↦ 𝟙 B, inferInstance, fun _ ↦ PUnit.{w + 1},
    fun _ ↦ Sigma.desc fun _ : PUnit.{w + 1} ↦ 𝟙 B, fun _ ↦ ?_⟩
  exact @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ hIso inferInstance ⟨by simp⟩

private lemma isLocallyConstantOver_of_arrowIso
    {ℰ : Type u} [Category.{v} ℰ] [HasCoproducts.{w} ℰ]
    {B₁ B₂ : ℰ} {X₁ : Over B₁} {X₂ : Over B₂}
    (eL : X₁.left ≅ X₂.left) (eB : B₁ ≅ B₂)
    (hw : eL.hom ≫ X₂.hom = X₁.hom ≫ eB.hom)
    (hX₁ : IsLocallyConstantOver X₁) :
    IsLocallyConstantOver X₂ := by
  rcases hX₁ with ⟨J, U, π, hπ, I, q, hpb⟩
  have hdesc : (Sigma.desc fun j ↦ π j ≫ eB.hom) = Sigma.desc π ≫ eB.hom := by
    ext j
    simp
  have : Epi (Sigma.desc fun j ↦ π j ≫ eB.hom) := by
    rw [hdesc]
    exact epi_comp (Sigma.desc π) eB.hom
  refine ⟨J, U, fun j ↦ π j ≫ eB.hom, inferInstance, I, fun j ↦ q j ≫ eL.hom, fun j ↦ ?_⟩
  exact IsPullback.of_iso (hpb j) (Iso.refl _) eL (Iso.refl _) eB
    (by simp) (by simp) (by simpa using hw.symm) (by simp)

/-- Locally constant objects are invariant under isomorphism in `Over B`. -/
theorem IsLocallyConstantOver.of_iso {ℰ : Type u} [Category.{v} ℰ] [HasCoproducts.{w} ℰ]
    {B : ℰ} {X Y : Over B} (hX : IsLocallyConstantOver X) (e : X ≅ Y) :
    IsLocallyConstantOver Y :=
  isLocallyConstantOver_of_arrowIso
    ((Over.forget B).mapIso e) (Iso.refl B) (by simp) hX

private lemma isPullback_sigmaMap_const_of_universal
    {ℰ : Type u} [Category.{v} ℰ] [HasPullbacks ℰ] [HasCoproducts.{w} ℰ]
    (hUni : HasUniversalCoproducts.{w} ℰ)
    {U' U : ℰ} (g : U' ⟶ U) (I : Type w) :
    IsPullback (Limits.Sigma.map fun _ : I ↦ g)
      (Sigma.desc fun _ : I ↦ 𝟙 U') (Sigma.desc fun _ : I ↦ 𝟙 U) g := by
  let d : (∐ fun _ : I ↦ U) ⟶ U := Sigma.desc fun _ : I ↦ 𝟙 U
  let d' : (∐ fun _ : I ↦ U') ⟶ U' := Sigma.desc fun _ : I ↦ 𝟙 U'
  let P : ℰ := pullback d g
  let p₁ : P ⟶ (∐ fun _ : I ↦ U) := pullback.fst d g
  let p₂ : P ⟶ U' := pullback.snd d g
  have hP : IsPullback p₁ p₂ d g := IsPullback.of_hasPullback d g
  let u : I → (U' ⟶ P) := fun i ↦
    pullback.lift (g ≫ Sigma.ι (fun _ : I ↦ U) i) (𝟙 U') (by simp [d])
  have hu_pb : ∀ i : I, IsPullback (u i) g p₁ (Sigma.ι (fun _ : I ↦ U) i) := by
    intro i
    have houter : IsPullback (u i ≫ p₂) g g (Sigma.ι (fun _ : I ↦ U) i ≫ d) := by
      have h1 : u i ≫ p₂ = 𝟙 U' := pullback.lift_snd _ _ _
      have h2 : Sigma.ι (fun _ : I ↦ U) i ≫ d = 𝟙 U := by simp [d]
      rw [h1, h2]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    exact IsPullback.of_right houter (by simp [u, p₁]) hP.flip
  have huniv : IsUniversalColimit (Cofan.mk (∐ fun _ : I ↦ U) (Sigma.ι (fun _ : I ↦ U))) :=
    (hUni I).isUniversalColimit (fun _ : I ↦ U) _ (coproductIsCoproduct (fun _ : I ↦ U))
  let c' : Cofan (fun _ : I ↦ U') := Cofan.mk P u
  have hc'_nonempty : Nonempty (IsColimit c') := by
    refine huniv c' (Discrete.natTrans fun _ ↦ g) p₁ ?_ ?_ ?_
    · ext ⟨i⟩
      simp [c', u, p₁]
    · intro ⟨i⟩ ⟨j⟩ hij
      cases Discrete.eq_of_hom hij
      have hsub : hij = 𝟙 (Discrete.mk i) := Subsingleton.elim _ _
      subst hsub
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    · rintro ⟨i⟩
      exact hu_pb i
  obtain ⟨hc'_lim⟩ := hc'_nonempty
  let e : (∐ fun _ : I ↦ U') ≅ P :=
    IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct (fun _ : I ↦ U')) hc'_lim
  have he_p₁ : e.hom ≫ p₁ = Limits.Sigma.map fun _ : I ↦ g := by
    apply Sigma.hom_ext
    intro i
    have h1 : Sigma.ι (fun _ : I ↦ U') i ≫ e.hom = u i :=
      IsColimit.comp_coconePointUniqueUpToIso_hom
        (coproductIsCoproduct (fun _ : I ↦ U')) hc'_lim ⟨i⟩
    rw [← Category.assoc, h1]
    simp [u, p₁]
  have he_p₂ : e.hom ≫ p₂ = d' := by
    apply Sigma.hom_ext
    intro i
    have h1 : Sigma.ι (fun _ : I ↦ U') i ≫ e.hom = u i :=
      IsColimit.comp_coconePointUniqueUpToIso_hom
        (coproductIsCoproduct (fun _ : I ↦ U')) hc'_lim ⟨i⟩
    rw [← Category.assoc, h1]
    simp [u, p₂, d']
  exact IsPullback.of_iso hP e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [← he_p₁])
    (by
      change p₂ ≫ 𝟙 U' = e.inv ≫ d'
      rw [Category.comp_id, ← he_p₂, Iso.inv_hom_id_assoc])
    (by simp [d]) (by simp)

/-- In any category with pullbacks, universal `w`-small coproducts, and pullback-stable
epimorphisms, locally constant objects are stable under arbitrary base change. -/
theorem IsLocallyConstantOver.pullback
    {ℰ : Type u} [Category.{v} ℰ] [HasPullbacks ℰ] [HasCoproducts.{w} ℰ]
    (hUni : HasUniversalCoproducts.{w} ℰ)
    [(MorphismProperty.epimorphisms ℰ).IsStableUnderBaseChange]
    {B B' : ℰ} (f : B' ⟶ B) {X : Over B} {X' : Over B'}
    (p : X'.left ⟶ X.left) (hpb : IsPullback p X'.hom X.hom f)
    (hX : IsLocallyConstantOver X) :
    IsLocallyConstantOver X' := by
  rcases hX with ⟨J, U, π, hπ, I, q, hq⟩
  let U' : J → ℰ := fun j ↦ Limits.pullback (π j) f
  let g : ∀ j, U' j ⟶ U j := fun j ↦ Limits.pullback.fst (π j) f
  let π' : ∀ j, U' j ⟶ B' := fun j ↦ Limits.pullback.snd (π j) f
  have hU' : ∀ j, IsPullback (g j) (π' j) (π j) f := fun j ↦ IsPullback.of_hasPullback (π j) f
  have : HasUniversalCoproductsOfShape ℰ J := hUni J
  let e : (∐ U') ≅ Limits.pullback (Sigma.desc π) f := sigmaPullbackIsoPullbackDesc π f
  have hπ_pb : IsPullback (Limits.pullback.fst (Sigma.desc π) f)
      (Limits.pullback.snd (Sigma.desc π) f) (Sigma.desc π) f :=
    IsPullback.of_hasPullback (Sigma.desc π) f
  have hepi_snd : Epi (Limits.pullback.snd (Sigma.desc π) f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hπ_pb hπ
  have he_comp : e.hom ≫ Limits.pullback.snd (Sigma.desc π) f = Sigma.desc π' :=
    sigmaPullbackIsoPullbackDesc_hom_snd π f
  have hepi_desc : Epi (Sigma.desc π') := by
    rw [← he_comp]
    exact epi_comp e.hom (Limits.pullback.snd (Sigma.desc π) f)
  let q' : ∀ j, (∐ fun _ : I j ↦ U' j) ⟶ X'.left := fun j ↦
    let hcop := isPullback_sigmaMap_const_of_universal hUni (g j) (I j)
    have hsq : ((Limits.Sigma.map fun _ : I j ↦ g j) ≫ q j) ≫ X.hom =
        ((Sigma.desc fun _ : I j ↦ 𝟙 (U' j)) ≫ π' j) ≫ f := by
      rw [Category.assoc, (hq j).w, ← Category.assoc, hcop.w, Category.assoc, (hU' j).w,
        Category.assoc]
    hpb.lift ((Limits.Sigma.map fun _ : I j ↦ g j) ≫ q j)
      ((Sigma.desc fun _ : I j ↦ 𝟙 (U' j)) ≫ π' j) hsq
  refine ⟨J, U', π', hepi_desc, I, q', fun j ↦ ?_⟩
  have hcop : IsPullback (Limits.Sigma.map fun _ : I j ↦ g j)
      (Sigma.desc fun _ : I j ↦ 𝟙 (U' j)) (Sigma.desc fun _ : I j ↦ 𝟙 (U j)) (g j) :=
    isPullback_sigmaMap_const_of_universal hUni (g j) (I j)
  have houter : IsPullback ((Limits.Sigma.map fun _ : I j ↦ g j) ≫ q j)
      (Sigma.desc fun _ : I j ↦ 𝟙 (U' j)) X.hom (g j ≫ π j) :=
    hcop.paste_horiz (hq j)
  have hq'_p : q' j ≫ p = (Limits.Sigma.map fun _ : I j ↦ g j) ≫ q j := hpb.lift_fst _ _ _
  have hq'_hom : q' j ≫ X'.hom = (Sigma.desc fun _ : I j ↦ 𝟙 (U' j)) ≫ π' j :=
    hpb.lift_snd _ _ _
  have houter' : IsPullback (q' j ≫ p) (Sigma.desc fun _ : I j ↦ 𝟙 (U' j)) X.hom (π' j ≫ f) := by
    simpa [hq'_p, (hU' j).w] using houter
  exact IsPullback.of_right houter' hq'_hom hpb

/-- In a Giraud topos, locally constant objects are stable under arbitrary base change. -/
theorem IsLocallyConstantOver.pullback_of_giraud
    {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) [HasCoproducts.{v} ℰ]
    {B B' : ℰ} (f : B' ⟶ B) {X : Over B} {X' : Over B'}
    (p : X'.left ⟶ X.left) (hpb : IsPullback p X'.hom X.hom f)
    (hX : IsLocallyConstantOver X) :
    IsLocallyConstantOver X' := by
  have : (MorphismProperty.epimorphisms ℰ).IsStableUnderBaseChange :=
    ⟨fun {X₁ Y₁ Y'₁ S₁ f₁ g₁ f'₁ g'₁} h hg ↦ by
      have : Epi g₁ := hg
      have : UniversalEffectiveEpi g₁ := hG.universalEffectiveEpi_of_epi g₁
      have : EffectiveEpi g'₁ := PaperLib.CategoryTheory.IsPullback.effectiveEpi_snd h
      infer_instance⟩
  exact IsLocallyConstantOver.pullback hG.hasUniversalCoproducts f p hpb hX

private lemma isLocallyConstantOver_mapOver_of_equivalence
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] [HasCoproducts.{w} 𝒞]
    {𝒟 : Type u₂} [Category.{v₂} 𝒟] [HasCoproducts.{w} 𝒟]
    (e : 𝒞 ≌ 𝒟) {B : 𝒞} (X : Over B) (hX : IsLocallyConstantOver X) :
    IsLocallyConstantOver (Over.mk (e.functor.map X.hom)) := by
  rcases hX with ⟨J, U, π, hπ, I, q, hpb⟩
  let cU : (∐ fun j ↦ e.functor.obj (U j)) ≅ e.functor.obj (∐ U) :=
    (Limits.PreservesCoproduct.iso e.functor U).symm
  have hcU_desc : cU.hom ≫ e.functor.map (Sigma.desc π) =
      Sigma.desc fun j ↦ e.functor.map (π j) := by
    apply Sigma.hom_ext
    intro j
    simp [cU]
  have : Epi (e.functor.map (Sigma.desc π)) := e.functor.map_epi (Sigma.desc π)
  have hepi : Epi (Sigma.desc fun j ↦ e.functor.map (π j)) := by
    rw [← hcU_desc]
    exact epi_comp cU.hom (e.functor.map (Sigma.desc π))
  let c : ∀ j, (∐ fun _ : I j ↦ e.functor.obj (U j)) ≅
      e.functor.obj (∐ fun _ : I j ↦ U j) :=
    fun j ↦ (Limits.PreservesCoproduct.iso e.functor (fun _ : I j ↦ U j)).symm
  have hc_desc : ∀ j, (c j).hom ≫ e.functor.map (Sigma.desc fun _ : I j ↦ 𝟙 (U j)) =
      Sigma.desc fun _ : I j ↦ 𝟙 (e.functor.obj (U j)) := fun j ↦ by
    apply Sigma.hom_ext
    intro i
    simp [c]
  refine ⟨J, fun j ↦ e.functor.obj (U j), fun j ↦ e.functor.map (π j), hepi,
    I, fun j ↦ (c j).hom ≫ e.functor.map (q j), fun j ↦ ?_⟩
  exact IsPullback.of_iso ((hpb j).map e.functor) (c j).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp [← hc_desc j]) (by simp) (by simp)

/-- Being locally constant over a base object is invariant under equivalences of categories. -/
theorem isLocallyConstantOver_mapOver_iff_of_equivalence
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] [HasCoproducts.{w} 𝒞]
    {𝒟 : Type u₂} [Category.{v₂} 𝒟] [HasCoproducts.{w} 𝒟]
    (e : 𝒞 ≌ 𝒟) {B : 𝒞} (X : Over B) :
    IsLocallyConstantOver (Over.mk (e.functor.map X.hom)) ↔ IsLocallyConstantOver X := by
  constructor
  · intro h
    have hinv := isLocallyConstantOver_mapOver_of_equivalence e.symm
      (Over.mk (e.functor.map X.hom)) h
    exact isLocallyConstantOver_of_arrowIso
      (e.unitIso.app X.left).symm (e.unitIso.app B).symm (by simp) hinv
  · exact isLocallyConstantOver_mapOver_of_equivalence e X

/-- An object over `B` in a Giraud topos is locally constant if and only if its image under the
canonical sheaf equivalence is locally constant. -/
theorem isLocallyConstantOver_giraudCanonicalSheafEquiv_iff
    {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) [HasCoproducts.{v} ℰ]
    [HasCoproducts.{v} (Sheaf (Sheaf.canonicalTopology ℰ) (Type v))]
    {B : ℰ} (X : Over B) :
    IsLocallyConstantOver (Over.mk (hG.canonicalSheafEquiv.functor.map X.hom)) ↔
      IsLocallyConstantOver X :=
  isLocallyConstantOver_mapOver_iff_of_equivalence hG.canonicalSheafEquiv X

/-- An object over `B` in a Giraud topos is locally constant if and only if its image under the
restricted Yoneda sheaf equivalence is locally constant. -/
theorem isLocallyConstantOver_giraudRestrictedYonedaEquiv_iff
    {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) [HasCoproducts.{v} ℰ]
    {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    {B : ℰ} (X : Over B) :
    IsLocallyConstantOver
        (Over.mk ((GrothendieckTopos.restrictedYonedaEquiv hG G hsep).functor.map X.hom)) ↔
      IsLocallyConstantOver X := by
  have : HasCoproducts.{v} (Sheaf (GrothendieckTopos.epimorphicTopology hG G hsep) (Type v)) :=
    (Sheaf.satisfiesGiraudAxioms (GrothendieckTopos.epimorphicTopology hG G hsep)).hasCoproducts
  exact isLocallyConstantOver_mapOver_iff_of_equivalence
    (GrothendieckTopos.restrictedYonedaEquiv hG G hsep) X

/-- For any types `B, I : Type w`, the projection `Prod.fst : B × I ⟶ B` is locally constant
over `B`. -/
theorem isLocallyConstantOver_prod_type (B I : Type w) :
    IsLocallyConstantOver (Over.mk (↾(_root_.Prod.fst : B × I → B))) := by
  have hconst : IsLocallyConstantOver (Over.mk (Sigma.desc fun _ : I ↦ 𝟙 B)) :=
    isLocallyConstantOver_const B I
  let eSigma : (Σ _ : I, B) ≅ B × I :=
    { hom := ↾fun p ↦ (p.2, p.1)
      inv := ↾fun p ↦ ⟨p.2, p.1⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let eL : (∐ fun _ : I ↦ B) ≅ B × I :=
    Types.coproductIso (fun _ : I ↦ B) ≪≫ eSigma
  refine isLocallyConstantOver_of_arrowIso eL (Iso.refl B) ?_ hconst
  apply Sigma.hom_ext
  intro i
  ext x
  simp [eL, eSigma]

/-- Every object over a discrete set `B : Type w` in `Type w` is locally constant over `B`. -/
theorem isLocallyConstantOver_type {B : Type w} (X : Over B) :
    IsLocallyConstantOver X := by
  let U : B → Type w := fun _ ↦ PUnit.{w + 1}
  let π : ∀ b : B, U b ⟶ B := fun b ↦ ↾fun _ ↦ b
  have hepi : Epi (Sigma.desc π) := by
    rw [epi_iff_surjective]
    intro b
    refine ⟨Sigma.ι U b PUnit.unit, ?_⟩
    exact ConcreteCategory.congr_hom (Sigma.ι_comp_desc π b) PUnit.unit
  let I : B → Type w := fun b ↦ { x : X.left // X.hom x = b }
  let q : ∀ b : B, (∐ fun _ : I b ↦ U b) ⟶ X.left := fun b ↦
    Sigma.desc fun x : I b ↦ (↾fun _ ↦ x.1 : U b ⟶ X.left)
  refine ⟨B, U, π, hepi, I, q, fun b ↦ ?_⟩
  have hw : q b ≫ X.hom = (Sigma.desc fun _ : I b ↦ 𝟙 (U b)) ≫ π b := by
    apply Sigma.hom_ext
    intro x
    ext _
    simpa [q, π] using x.2
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ ↾fun z ↦ Sigma.ι (fun _ : I b ↦ U b)
      ⟨s.fst z, ConcreteCategory.congr_hom s.condition z⟩ PUnit.unit)
    (fun s ↦ by
      ext z
      exact ConcreteCategory.congr_hom
        (Sigma.ι_comp_desc (fun x : I b ↦ (↾fun _ ↦ x.1 : U b ⟶ X.left)) _) PUnit.unit)
    (fun s ↦ by
      ext z)
    (fun s m hm₁ _ ↦ by
      ext z
      obtain ⟨i, u, hmz⟩ :=
        Cofan.inj_jointly_surjective_of_isColimit (coproductIsCoproduct (fun _ : I b ↦ U b)) (m z)
      have hi1 : i.1 = s.fst z := by
        have h1 := ConcreteCategory.congr_hom hm₁ z
        change q b (m z) = s.fst z at h1
        rw [← hmz] at h1
        have h2 : q b (Sigma.ι (fun _ : I b ↦ U b) i u) = i.1 := by
          simp [q]
        exact h2.symm.trans h1
      have hi : i = ⟨s.fst z, ConcreteCategory.congr_hom s.condition z⟩ := Subtype.ext hi1
      have hu : u = PUnit.unit := Subsingleton.elim _ _
      change m z = _
      rw [← hmz, hi, hu]
      rfl))

/-- The terminal sheaf in the Sierpiński topos `Sheaf (⊥ : GrothendieckTopology Bool) (Type 0)`. -/
@[expose] def sierpinskiTerminalSheaf : Sheaf (⊥ : GrothendieckTopology Bool) (Type 0) where
  obj := (Functor.const Boolᵒᵖ).obj PUnit
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_bot

/-- The open subsheaf of `sierpinskiTerminalSheaf` supported at the open point `false : Bool`
(taking `PUnit` at `false` and `PEmpty` at `true`). -/
@[expose] def sierpinskiOpenSheaf : Sheaf (⊥ : GrothendieckTopology Bool) (Type 0) where
  obj :=
    { obj := fun b ↦ match b with
        | ⟨false⟩ => PUnit
        | ⟨true⟩ => PEmpty
      map := fun {b₁ b₂} f ↦ by
        rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
        · exact 𝟙 PUnit
        · exact absurd f.unop.le (by decide)
        · exact ↾PEmpty.elim
        · exact ↾PEmpty.elim
      map_id := fun b ↦ by
        rcases b with ⟨_ | _⟩
        · rfl
        · ext x; exact PEmpty.elim x
      map_comp := fun {b₁ b₂ b₃} f g ↦ by
        rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩ <;> rcases b₃ with ⟨_ | _⟩
        · rfl
        · exact absurd g.unop.le (by decide)
        · exact absurd f.unop.le (by decide)
        · exact absurd f.unop.le (by decide)
        · ext x
        · ext x; exact PEmpty.elim x
        · ext x
        · ext x; exact PEmpty.elim x }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_bot

/-- The canonical monomorphism `sierpinskiOpenSheaf ⟶ sierpinskiTerminalSheaf`. -/
@[expose] def sierpinskiOpenHom : sierpinskiOpenSheaf ⟶ sierpinskiTerminalSheaf where
  hom :=
    { app := fun _ ↦ ↾fun _ ↦ PUnit.unit
      naturality := fun _ _ _ ↦ rfl }

/-- Evaluation of `sierpinskiTerminalSheaf` at any object `b : Boolᵒᵖ`. -/
@[simp] lemma sierpinskiTerminalSheaf_obj_obj (b : Boolᵒᵖ) :
    sierpinskiTerminalSheaf.obj.obj b = PUnit :=
  rfl

/-- Evaluation of `sierpinskiOpenSheaf` at `Opposite.op false`. -/
@[simp] lemma sierpinskiOpenSheaf_obj_obj_false :
    sierpinskiOpenSheaf.obj.obj (Opposite.op false) = PUnit :=
  rfl

/-- Evaluation of `sierpinskiOpenSheaf` at `Opposite.op true`. -/
@[simp] lemma sierpinskiOpenSheaf_obj_obj_true :
    sierpinskiOpenSheaf.obj.obj (Opposite.op true) = PEmpty :=
  rfl

/-- In the Sierpiński topos `Sheaf (⊥ : GrothendieckTopology Bool) (Type 0)`, the open subsheaf
`sierpinskiOpenHom : sierpinskiOpenSheaf ⟶ sierpinskiTerminalSheaf` is not locally constant. -/
theorem not_isLocallyConstantOver_sierpinskiOpenSheaf :
    ¬ IsLocallyConstantOver (Over.mk sierpinskiOpenHom) := by
  rintro ⟨J, U, π, hπ, I, q, hpb⟩
  let S : Sheaf (⊥ : GrothendieckTopology Bool) (Type 0) :=
    { obj :=
        { obj := fun b ↦ match b with
            | ⟨false⟩ => PUnit
            | ⟨true⟩ => Bool
          map := fun {b₁ b₂} f ↦ by
            rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
            · exact 𝟙 PUnit
            · exact absurd f.unop.le (by decide)
            · exact ↾fun _ ↦ PUnit.unit
            · exact ↾fun x ↦ x
          map_id := fun b ↦ by
            rcases b with ⟨_ | _⟩ <;> ext x; rfl
          map_comp := fun {b₁ b₂ b₃} f g ↦ by
            rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩ <;> rcases b₃ with ⟨_ | _⟩
            · rfl
            · exact absurd g.unop.le (by decide)
            · exact absurd f.unop.le (by decide)
            · exact absurd f.unop.le (by decide)
            · rfl
            · exact absurd g.unop.le (by decide)
            · rfl
            · rfl }
      property := by
        rw [isSheaf_iff_isSheaf_of_type]
        exact Presieve.isSheaf_bot }
  let f₁ : sierpinskiTerminalSheaf ⟶ S :=
    ⟨{ app := fun b ↦ (match b with
          | ⟨false⟩ => ↾fun _ ↦ PUnit.unit
          | ⟨true⟩ => ↾fun _ ↦ true),
        naturality := fun {b₁ b₂} f ↦ by
          rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
          · rfl
          · exact absurd f.unop.le (by decide)
          · rfl
          · rfl }⟩
  let f₂ : sierpinskiTerminalSheaf ⟶ S :=
    ⟨{ app := fun b ↦ (match b with
          | ⟨false⟩ => ↾fun _ ↦ PUnit.unit
          | ⟨true⟩ => ↾fun _ ↦ false),
        naturality := fun {b₁ b₂} f ↦ by
          rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
          · rfl
          · exact absurd f.unop.le (by decide)
          · rfl
          · rfl }⟩
  have hnonempty : ∃ (j : J), Nonempty ((U j).obj.obj (Opposite.op true)) := by
    by_contra hnone
    push Not at hnone
    have hcomp : Sigma.desc π ≫ f₁ = Sigma.desc π ≫ f₂ := by
      apply Sigma.hom_ext
      intro j
      ext b x
      rcases b with ⟨_ | _⟩
      · rfl
      · exact (hnone j).elim x
    have heq := hπ.left_cancellation f₁ f₂ hcomp
    have htf := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun h ↦ h.hom) heq)
      (Opposite.op true)) PUnit.unit
    simp [f₁, f₂] at htf
  obtain ⟨j, ⟨u₀⟩⟩ := hnonempty
  have hempty : IsEmpty (I j) := by
    refine ⟨fun i ↦ ?_⟩
    have x0 : PEmpty :=
      ((Sigma.ι (fun _ : I j ↦ U j) i ≫ q j).hom.app (Opposite.op true)) u₀
    exact PEmpty.elim x0
  let u₁ : (U j).obj.obj (Opposite.op false) :=
    (U j).obj.map (homOfLE (Bool.false_le true)).op u₀
  let v : sierpinskiOpenSheaf ⟶ U j :=
    ⟨{ app := fun b ↦ (match b with
          | ⟨false⟩ => ↾fun _ ↦ u₁
          | ⟨true⟩ => ↾PEmpty.elim),
        naturality := fun {b₁ b₂} f ↦ by
          rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
          · ext x
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf
            simp
          · exact absurd f.unop.le (by decide)
          · ext x
            exact PEmpty.elim x
          · ext x
            exact PEmpty.elim x }⟩
  have hcone : (𝟙 sierpinskiOpenSheaf) ≫ sierpinskiOpenHom = v ≫ π j := by
    ext b x
    rfl
  let l : sierpinskiOpenSheaf ⟶ (∐ fun _ : I j ↦ U j) :=
    (hpb j).lift (𝟙 sierpinskiOpenSheaf) v hcone
  have hlq : l ≫ q j = 𝟙 sierpinskiOpenSheaf := (hpb j).lift_fst _ _ _
  let B2 : Sheaf (⊥ : GrothendieckTopology Bool) (Type 0) :=
    { obj := (Functor.const Boolᵒᵖ).obj Bool
      property := by
        rw [isSheaf_iff_isSheaf_of_type]
        exact Presieve.isSheaf_bot }
  let g₁ : sierpinskiOpenSheaf ⟶ B2 :=
    ⟨{ app := fun b ↦ (match b with
          | ⟨false⟩ => ↾fun _ ↦ true
          | ⟨true⟩ => ↾PEmpty.elim),
        naturality := fun {b₁ b₂} f ↦ by
          rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
          · rfl
          · exact absurd f.unop.le (by decide)
          · ext x
            exact PEmpty.elim x
          · ext x
            exact PEmpty.elim x }⟩
  let g₂ : sierpinskiOpenSheaf ⟶ B2 :=
    ⟨{ app := fun b ↦ (match b with
          | ⟨false⟩ => ↾fun _ ↦ false
          | ⟨true⟩ => ↾PEmpty.elim),
        naturality := fun {b₁ b₂} f ↦ by
          rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
          · rfl
          · exact absurd f.unop.le (by decide)
          · ext x
            exact PEmpty.elim x
          · ext x
            exact PEmpty.elim x }⟩
  have hqg : q j ≫ g₁ = q j ≫ g₂ := by
    apply Sigma.hom_ext
    intro i
    exact IsEmpty.elim hempty i
  have hg : g₁ = g₂ := by
    calc g₁ = 𝟙 sierpinskiOpenSheaf ≫ g₁ := (Category.id_comp g₁).symm
      _ = (l ≫ q j) ≫ g₁ := by rw [hlq]
      _ = l ≫ (q j ≫ g₁) := Category.assoc _ _ _
      _ = l ≫ (q j ≫ g₂) := by rw [hqg]
      _ = (l ≫ q j) ≫ g₂ := (Category.assoc _ _ _).symm
      _ = 𝟙 sierpinskiOpenSheaf ≫ g₂ := by rw [hlq]
      _ = g₂ := Category.id_comp g₂
  have htf := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun h ↦ h.hom) hg)
    (Opposite.op false)) PUnit.unit
  simp [g₁, g₂] at htf

end PaperLib.CategoryTheory.Sites

end
