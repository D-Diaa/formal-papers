/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance

/-!
# Zariski Gluing and Thickening Reduction for Small Étale Base Change

This module establishes the Zariski gluing, affine reduction, thickening, two-out-of-three, and
nilradical reduction infrastructure for Grothendieck's topological invariance of the small étale
site along universal homeomorphisms, under standard Lean axioms:

1. **Helpers on `X.Etale` and base change**: private categorical and pullback utilities for
   `Etale.forget`, `smallEtaleBaseChange`, and `Scheme.GlueData`.
2. **Zariski gluing of local étale lifts** (`exists_smallEtaleBaseChange_iso_of_local_lifts`,
   `essSurj_smallEtaleBaseChange_of_local_lifts`): for a universal homeomorphism `f : X ⟶ Y`,
   an étale `X`-scheme `Wh : WL ⟶ X` lies in the essential image of `f.smallEtaleBaseChange`
   whenever every point of `WL` admits an open neighborhood that lifts along `f`.
3. **Affine chart reduction and thickenings** (`essSurj_smallEtaleBaseChange_of_affine_lifts`,
   `essSurj_smallEtaleBaseChange_Spec_of_affine`, `essSurj_smallEtaleBaseChange_of_forall_Spec`,
   `essSurj_smallEtaleBaseChange_of_isThickening`): essential surjectivity of
   `f.smallEtaleBaseChange` reduces to lifting affine étale schemes along affine universal
   homeomorphisms `Spec.map φ`, and holds unconditionally for every thickening `i : X₀ ⟶ X`.
4. **Two-out-of-three and nilradical reduction** (`essSurj_smallEtaleBaseChange_of_iso`,
   `essSurj_smallEtaleBaseChange_comp`, `essSurj_smallEtaleBaseChange_of_comp_left`,
   `essSurj_smallEtaleBaseChange_of_comp_right`, `nilradical_le_comap`,
   `isUniversalHomeomorphism_Spec_quotient_nilradical`,
   `essSurj_smallEtaleBaseChange_Spec_of_quotient_nilradical`): essential surjectivity satisfies
   closure under isomorphisms and composition as well as left and right cancellation (when the
   first factor is a universal homeomorphism), reducing affine universal homeomorphisms to
   injective universal homeomorphisms between reduced rings.
-/

public noncomputable section

open CategoryTheory Limits MorphismProperty TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### 1. Helpers on `X.Etale` and Base Change -/

section EtaleHelpers

private lemma isIso_of_isOpenImmersion_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (hf : Function.Surjective f) : IsIso f := by
  refine isIso_of_isOpenImmersion_of_opensRange_eq_top f ?_
  ext y
  exact ⟨fun _ ↦ trivial, fun _ ↦ hf y⟩

private abbrev etObj {X : Scheme.{u}} (V : X.Etale) : Scheme.{u} :=
  ((Etale.forget X).obj V).left

private abbrev etHom {X : Scheme.{u}} (V : X.Etale) : etObj V ⟶ X :=
  ((Etale.forget X).obj V).hom

private abbrev etMap {X : Scheme.{u}} {A B : X.Etale} (g : A ⟶ B) : etObj A ⟶ etObj B :=
  ((Etale.forget X).map g).left

private lemma etale_forget_hom_ext {X : Scheme.{u}} {A B : X.Etale} {g₁ g₂ : A ⟶ B}
    (h : etMap g₁ = etMap g₂) : g₁ = g₂ :=
  (Etale.forget X).map_injective (Over.OverMorphism.ext h)

private def etaleHomMk {X : Scheme.{u}} {A B : X.Etale} (g : etObj A ⟶ etObj B)
    (hg : g ≫ etHom B = etHom A) : A ⟶ B :=
  (Etale.forget X).preimage (Over.homMk g hg)

@[simp]
private lemma etaleHomMk_map {X : Scheme.{u}} {A B : X.Etale} (g : etObj A ⟶ etObj B)
    (hg : g ≫ etHom B = etHom A) : etMap (etaleHomMk g hg) = g :=
  congrArg CommaMorphism.left ((Etale.forget X).map_preimage _)

private def etaleIsoMk {X : Scheme.{u}} {A B : X.Etale} (e : etObj A ≅ etObj B)
    (he : e.hom ≫ etHom B = etHom A) : A ≅ B :=
  (Etale.forgetFullyFaithful X).preimageIso (Over.isoMk e he)

@[simp]
private lemma etaleIsoMk_hom_map {X : Scheme.{u}} {A B : X.Etale} (e : etObj A ≅ etObj B)
    (he : e.hom ≫ etHom B = etHom A) : etMap (etaleIsoMk e he).hom = e.hom :=
  congrArg CommaMorphism.left ((Etale.forgetFullyFaithful X).map_preimage _)

@[simp]
private lemma etaleIsoMk_inv_map {X : Scheme.{u}} {A B : X.Etale} (e : etObj A ≅ etObj B)
    (he : e.hom ≫ etHom B = etHom A) : etMap (etaleIsoMk e he).inv = e.inv :=
  congrArg CommaMorphism.left ((Etale.forgetFullyFaithful X).map_preimage _)

private lemma etale_comp_map {X : Scheme.{u}} {A B C : X.Etale} (g : A ⟶ B) (h : B ⟶ C) :
    etMap (g ≫ h) = etMap g ≫ etMap h :=
  congrArg CommaMorphism.left ((Etale.forget X).map_comp g h)

private lemma etale_id_map {X : Scheme.{u}} (A : X.Etale) :
    etMap (𝟙 A : A ⟶ A) = 𝟙 (etObj A) :=
  congrArg CommaMorphism.left ((Etale.forget X).map_id A)

private lemma etale_hom_w {X : Scheme.{u}} {A B : X.Etale} (g : A ⟶ B) :
    etMap g ≫ etHom B = etHom A :=
  Over.w ((Etale.forget X).map g)

private lemma etale_iso_isIso_map {X : Scheme.{u}} {A B : X.Etale} (e : A ≅ B) :
    IsIso (etMap e.hom) :=
  ((Etale.forget X ⋙ Over.forget X).mapIso e).isIso_hom

private def etObjMkIso {X W : Scheme.{u}} (p : W ⟶ X) [Etale p] :
    etObj (Etale.mk p) ≅ W :=
  Iso.refl W

private lemma etObjMkIso_hom_comp {X W : Scheme.{u}} (p : W ⟶ X) [Etale p] :
    (etObjMkIso p).hom ≫ p = etHom (Etale.mk p) :=
  Category.id_comp p

private lemma etObjMkIso_inv_comp {X W : Scheme.{u}} (p : W ⟶ X) [Etale p] :
    (etObjMkIso p).inv ≫ etHom (Etale.mk p) = p :=
  Category.id_comp p

private def etaleIsoMkTarget {X W : Scheme.{u}} {A : X.Etale} (q : W ⟶ X) [Etale q]
    (e : etObj A ≅ W) (he : e.hom ≫ q = etHom A) : A ≅ Etale.mk q :=
  etaleIsoMk (e ≪≫ (etObjMkIso q).symm)
    (by rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, etObjMkIso_inv_comp, he])

private lemma etaleIsoMkTarget_hom_map {X W : Scheme.{u}} {A : X.Etale} (q : W ⟶ X) [Etale q]
    (e : etObj A ≅ W) (he : e.hom ≫ q = etHom A) :
    etMap (etaleIsoMkTarget q e he).hom ≫ (etObjMkIso q).hom = e.hom := by
  rw [etaleIsoMkTarget, etaleIsoMk_hom_map, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private def etaleHomMkTarget {X W : Scheme.{u}} {A : X.Etale} (q : W ⟶ X) [Etale q]
    (g : etObj A ⟶ W) (hg : g ≫ q = etHom A) : A ⟶ Etale.mk q :=
  etaleHomMk (g ≫ (etObjMkIso q).inv)
    (by rw [Category.assoc, etObjMkIso_inv_comp, hg])

private lemma etaleHomMkTarget_map {X W : Scheme.{u}} {A : X.Etale} (q : W ⟶ X) [Etale q]
    (g : etObj A ⟶ W) (hg : g ≫ q = etHom A) :
    etMap (etaleHomMkTarget q g hg) ≫ (etObjMkIso q).hom = g := by
  rw [etaleHomMkTarget, etaleHomMk_map, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def baseChangeLeftIso {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    etObj (f.smallEtaleBaseChange.obj V) ≅ pullback (etHom V) f :=
  Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V)

private def baseChangeFst {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    etObj (f.smallEtaleBaseChange.obj V) ⟶ etObj V :=
  (baseChangeLeftIso f V).hom ≫ pullback.fst (etHom V) f

private lemma baseChangeLeftIso_hom_snd {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    (baseChangeLeftIso f V).hom ≫ pullback.snd (etHom V) f =
      etHom (f.smallEtaleBaseChange.obj V) :=
  Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app V)

private lemma isPullback_baseChangeFst {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    IsPullback (baseChangeFst f V) (etHom (f.smallEtaleBaseChange.obj V)) (etHom V) f :=
  IsPullback.of_iso (IsPullback.of_hasPullback (etHom V) f) (baseChangeLeftIso f V).symm
    (Iso.refl (etObj V)) (Iso.refl X) (Iso.refl Y)
    (by rw [Iso.symm_hom, Iso.refl_hom, baseChangeFst, Iso.inv_hom_id_assoc, Category.comp_id])
    (by
      rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, ← baseChangeLeftIso_hom_snd f V,
        Iso.inv_hom_id_assoc])
    (by simp)
    (by simp)

private lemma baseChange_map_comp_fst {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Y.Etale} (g : A ⟶ B) :
    etMap (f.smallEtaleBaseChange.map g) ≫ baseChangeFst f B =
      baseChangeFst f A ≫ etMap g := by
  have hnat : etMap (f.smallEtaleBaseChange.map g) ≫ (baseChangeLeftIso f B).hom =
      (baseChangeLeftIso f A).hom ≫ ((Over.pullback f).map ((Etale.forget Y).map g)).left :=
    congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality g)
  have hfst : ((Over.pullback f).map ((Etale.forget Y).map g)).left ≫ pullback.fst (etHom B) f =
      pullback.fst (etHom A) f ≫ etMap g :=
    pullback.lift_fst _ _ _
  dsimp only [baseChangeFst]
  rw [← Category.assoc, hnat, Category.assoc, hfst, ← Category.assoc]

private lemma baseChange_map_comp_snd {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Y.Etale} (g : A ⟶ B) :
    etMap (f.smallEtaleBaseChange.map g) ≫ etHom (f.smallEtaleBaseChange.obj B) =
      etHom (f.smallEtaleBaseChange.obj A) :=
  etale_hom_w (f.smallEtaleBaseChange.map g)

private lemma isPullback_smallEtaleBaseChange_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Y.Etale} (g : A ⟶ B) :
    IsPullback (baseChangeFst f A) (etMap (f.smallEtaleBaseChange.map g))
      (etMap g) (baseChangeFst f B) := by
  have h1 := isPullback_baseChangeFst f A
  have h2 := isPullback_baseChangeFst f B
  refine IsPullback.of_bot ?_ (baseChange_map_comp_fst f g).symm h2
  have hcomp : etMap g ≫ etHom B = etHom A := etale_hom_w g
  simpa only [baseChange_map_comp_snd f g, hcomp] using h1

private lemma isOpenImmersion_smallEtaleBaseChange_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Y.Etale} (g : A ⟶ B) [IsOpenImmersion (etMap g)] :
    IsOpenImmersion (etMap (f.smallEtaleBaseChange.map g)) :=
  MorphismProperty.of_isPullback (isPullback_smallEtaleBaseChange_map f g) inferInstance

private lemma isPullback_smallEtaleBaseChange_of_isPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B C D : Y.Etale} {g₁ : A ⟶ B} {g₂ : A ⟶ C} {h₁ : B ⟶ D} {h₂ : C ⟶ D}
    (hpb : IsPullback (etMap g₁) (etMap g₂) (etMap h₁) (etMap h₂)) :
    IsPullback (etMap (f.smallEtaleBaseChange.map g₁)) (etMap (f.smallEtaleBaseChange.map g₂))
      (etMap (f.smallEtaleBaseChange.map h₁)) (etMap (f.smallEtaleBaseChange.map h₂)) := by
  have hpbA := isPullback_baseChangeFst f A
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · have hcomm : g₁ ≫ h₁ = g₂ ≫ h₂ := etale_forget_hom_ext hpb.w
    have hmap := congrArg etMap (congrArg f.smallEtaleBaseChange.map hcomm)
    simpa only [Functor.map_comp, etale_comp_map] using hmap
  · intro s
    have hfst : (s.fst ≫ baseChangeFst f B) ≫ etMap h₁ =
        (s.snd ≫ baseChangeFst f C) ≫ etMap h₂ := by
      rw [Category.assoc, ← baseChange_map_comp_fst f h₁, ← Category.assoc, s.condition,
        Category.assoc, baseChange_map_comp_fst f h₂, ← Category.assoc]
    let u : s.pt ⟶ etObj A := hpb.lift (s.fst ≫ baseChangeFst f B)
      (s.snd ≫ baseChangeFst f C) hfst
    refine hpbA.lift u (s.fst ≫ etHom (f.smallEtaleBaseChange.obj B)) ?_
    have hA : etMap g₁ ≫ etHom B = etHom A := etale_hom_w g₁
    rw [← hA, ← Category.assoc, hpb.lift_fst, Category.assoc,
      (isPullback_baseChangeFst f B).w, ← Category.assoc]
  · intro s
    refine (isPullback_baseChangeFst f B).hom_ext ?_ ?_
    · rw [Category.assoc, baseChange_map_comp_fst f g₁, hpbA.lift_fst_assoc, hpb.lift_fst]
    · rw [Category.assoc, baseChange_map_comp_snd f g₁, hpbA.lift_snd]
  · intro s
    refine (isPullback_baseChangeFst f C).hom_ext ?_ ?_
    · rw [Category.assoc, baseChange_map_comp_fst f g₂, hpbA.lift_fst_assoc, hpb.lift_snd]
    · rw [Category.assoc, baseChange_map_comp_snd f g₂, hpbA.lift_snd]
      rw [← baseChange_map_comp_snd f h₁, ← Category.assoc, s.condition, Category.assoc,
        baseChange_map_comp_snd f h₂]
  · intro s m hm₁ hm₂
    refine hpbA.hom_ext ?_ ?_
    · rw [hpbA.lift_fst]
      refine hpb.hom_ext ?_ ?_
      · rw [hpb.lift_fst, Category.assoc, ← baseChange_map_comp_fst f g₁, ← Category.assoc, hm₁]
      · rw [hpb.lift_snd, Category.assoc, ← baseChange_map_comp_fst f g₂, ← Category.assoc, hm₂]
    · rw [hpbA.lift_snd, ← baseChange_map_comp_snd f g₁, ← Category.assoc, hm₁]

private def baseChangeMkIsoOfPullback {X Y A B : Scheme.{u}} (f : X ⟶ Y)
    (p : A ⟶ Y) [Etale p] (p₀ : B ⟶ X) [Etale p₀]
    (e : pullback p f ≅ B) (he : e.hom ≫ p₀ = pullback.snd p f) :
    f.smallEtaleBaseChange.obj (Etale.mk p) ≅ Etale.mk p₀ :=
  (Etale.forgetFullyFaithful X).preimageIso <|
    (f.smallEtaleBaseChangeCompForgetIso.app (Etale.mk p)) ≪≫ Over.isoMk e he

private def glueDataDesc (D : Scheme.GlueData.{u}) (Y : Scheme.{u})
    (g : ∀ i : D.J, D.U i ⟶ Y)
    (hg : ∀ i j : D.J, D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j) :
    D.glued ⟶ Y :=
  Multicoequalizer.desc D.toGlueData.diagram Y g (fun p ↦ hg p.1 p.2)

private lemma glueData_ι_desc (D : Scheme.GlueData.{u}) (Y : Scheme.{u})
    (g : ∀ i : D.J, D.U i ⟶ Y)
    (hg : ∀ i j : D.J, D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j) (i : D.J) :
    D.ι i ≫ glueDataDesc D Y g hg = g i :=
  Multicoequalizer.π_desc D.toGlueData.diagram Y g (fun p ↦ hg p.1 p.2) i

private lemma etale_of_openCover {X Y : Scheme.{u}} (f : X ⟶ Y) (𝒰 : X.OpenCover)
    (h : ∀ i, Etale (𝒰.f i ≫ f)) : Etale f := by
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u}) (Q := RingHom.Etale)
  exact IsZariskiLocalAtSource.of_openCover (P := @Etale.{u}) 𝒰 h

private lemma etale_resLE {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) : Etale (f.resLE U V e) := by
  have : Etale (f.resLE U V e ≫ U.ι) := by
    rw [Scheme.Hom.resLE_comp_ι f e]
    exact MorphismProperty.comp_mem @Etale V.ι f inferInstance inferInstance
  exact Etale.of_comp (f.resLE U V e) U.ι

end EtaleHelpers

/-! ### 2. Zariski Gluing of Local Étale Lifts -/

section ZariskiGluing

private lemma glueOverlap_beta_isIso {X Y WL : Scheme.{u}} (f : X ⟶ Y)
    {U : WL → WL.Opens} {V : WL → Y.Etale}
    (e_iso : ∀ i : WL, etObj (f.smallEtaleBaseChange.obj (V i)) ≅ (U i).toScheme)
    (O : ∀ i : WL, WL → (etObj (V i)).Opens)
    (hp_preimage_O : ∀ i j : WL,
      baseChangeFst f (V i) ⁻¹ᵁ O i j = (e_iso i).hom ⁻¹ᵁ ((U i).ι ⁻¹ᵁ (U j)))
    (i j : WL)
    (β_hom : (baseChangeFst f (V i) ⁻¹ᵁ O i j).toScheme ⟶ (U i ⊓ U j).toScheme)
    (hβ_comp : β_hom ≫ (U i ⊓ U j).ι =
      (baseChangeFst f (V i) ⁻¹ᵁ O i j).ι ≫ (e_iso i).hom ≫ (U i).ι) :
    IsIso β_hom := by
  have hcomp_open : IsOpenImmersion (β_hom ≫ (U i ⊓ U j).ι) := by
    rw [hβ_comp]
    exact MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance
      (MorphismProperty.comp_mem @IsOpenImmersion (e_iso i).hom (U i).ι
        inferInstance inferInstance)
  have hopen : IsOpenImmersion β_hom := IsOpenImmersion.of_comp β_hom (U i ⊓ U j).ι
  refine isIso_of_isOpenImmersion_of_surjective β_hom fun y ↦ ?_
  let y_i : (U i).toScheme := ⟨y.1, y.2.1⟩
  let x₀ : etObj (f.smallEtaleBaseChange.obj (V i)) := (e_iso i).inv y_i
  have hx₀_eq : (e_iso i).hom x₀ = y_i := by
    change ((e_iso i).inv ≫ (e_iso i).hom) y_i = y_i
    rw [Iso.inv_hom_id]; rfl
  have hx₀_mem : x₀ ∈ baseChangeFst f (V i) ⁻¹ᵁ O i j := by
    rw [hp_preimage_O i j]
    change (U i).ι ((e_iso i).hom x₀) ∈ U j
    rw [hx₀_eq]
    exact y.2.2
  refine ⟨⟨x₀, hx₀_mem⟩, ?_⟩
  apply (U i ⊓ U j).ι.isOpenEmbedding.injective
  change (β_hom ≫ (U i ⊓ U j).ι) ⟨x₀, hx₀_mem⟩ = (U i ⊓ U j).ι y
  rw [hβ_comp]
  change (U i).ι ((e_iso i).hom x₀) = (U i ⊓ U j).ι y
  rw [hx₀_eq]
  rfl

private lemma glueOverlap_range_subset {X Y WL : Scheme.{u}} (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] {Wh : WL ⟶ X} [Etale Wh]
    {U : WL → WL.Opens} {V : WL → Y.Etale}
    (e_iso : ∀ i : WL, etObj (f.smallEtaleBaseChange.obj (V i)) ≅ (U i).toScheme)
    (O : ∀ i : WL, WL → (etObj (V i)).Opens)
    (hp_preimage_O : ∀ i j : WL,
      baseChangeFst f (V i) ⁻¹ᵁ O i j = (e_iso i).hom ⁻¹ᵁ ((U i).ι ⁻¹ᵁ (U j)))
    (V_ov : WL → WL → Y.Etale)
    (e_ov : ∀ i j : WL, etObj (V_ov i j) ≅ (O i j).toScheme)
    (inc : ∀ i j : WL, V_ov i j ⟶ V i)
    (hinc_map : ∀ i j : WL, etMap (inc i j) = (e_ov i j).hom ≫ (O i j).ι)
    (ιW : ∀ i : WL, f.smallEtaleBaseChange.obj (V i) ⟶ Etale.mk Wh)
    (hιW_map : ∀ i : WL, etMap (ιW i) ≫ (etObjMkIso Wh).hom = (e_iso i).hom ≫ (U i).ι)
    (t_X : ∀ i j : WL,
      f.smallEtaleBaseChange.obj (V_ov i j) ≅ f.smallEtaleBaseChange.obj (V_ov j i))
    (t_Y : ∀ i j : WL, V_ov i j ≅ V_ov j i)
    (ht_Y_map : ∀ i j : WL, f.smallEtaleBaseChange.map (t_Y i j).hom = (t_X i j).hom)
    (ht_X_ιW : ∀ i j : WL,
      (t_X i j).hom ≫ f.smallEtaleBaseChange.map (inc j i) ≫ ιW j =
        f.smallEtaleBaseChange.map (inc i j) ≫ ιW i)
    (i j k : WL) :
    Set.range (pullback.fst (O i j).ι (O i k).ι ≫
        ((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom) ≫ (O j i).ι) ⊆
      Set.range (O j k).ι := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι]
  let v_ij : (O i j).toScheme := pullback.fst (O i j).ι (O i k).ι z
  let v_ik : (O i k).toScheme := pullback.snd (O i j).ι (O i k).ι z
  have hcond : (O i j).ι v_ij = (O i k).ι v_ik := by
    change (pullback.fst (O i j).ι (O i k).ι ≫ (O i j).ι) z =
      (pullback.snd (O i j).ι (O i k).ι ≫ (O i k).ι) z
    rw [pullback.condition]
  let p_ov : etObj (f.smallEtaleBaseChange.obj (V_ov i j)) ⟶ etObj (V_ov i j) :=
    baseChangeFst f (V_ov i j)
  have : IsUniversalHomeomorphism p_ov :=
    MorphismProperty.of_isPullback (isPullback_baseChangeFst f (V_ov i j)).flip inferInstance
  obtain ⟨x_ij, hx_ij⟩ := p_ov.surjective ((e_ov i j).inv v_ij)
  let x_i : etObj (f.smallEtaleBaseChange.obj (V i)) :=
    etMap (f.smallEtaleBaseChange.map (inc i j)) x_ij
  let x_j : etObj (f.smallEtaleBaseChange.obj (V j)) :=
    etMap (f.smallEtaleBaseChange.map (inc j i)) (etMap (t_X i j).hom x_ij)
  have hpx_i : baseChangeFst f (V i) x_i = (O i j).ι v_ij := by
    change (etMap (f.smallEtaleBaseChange.map (inc i j)) ≫ baseChangeFst f (V i)) x_ij = _
    rw [baseChange_map_comp_fst, hinc_map]
    change ((e_ov i j).hom ≫ (O i j).ι) (p_ov x_ij) = (O i j).ι v_ij
    rw [hx_ij]
    change ((e_ov i j).inv ≫ (e_ov i j).hom ≫ (O i j).ι) v_ij = _
    rw [Iso.inv_hom_id_assoc]
  have hpx_j : baseChangeFst f (V j) x_j =
      (((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom) ≫ (O j i).ι) v_ij := by
    have hcomp_eq : etMap (t_X i j).hom ≫ etMap (f.smallEtaleBaseChange.map (inc j i)) ≫
        baseChangeFst f (V j) = p_ov ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom ≫ (O j i).ι := by
      rw [← ht_Y_map i j, baseChange_map_comp_fst, hinc_map,
        ← Category.assoc, baseChange_map_comp_fst, Category.assoc]
    change (etMap (t_X i j).hom ≫ etMap (f.smallEtaleBaseChange.map (inc j i)) ≫
      baseChangeFst f (V j)) x_ij = _
    rw [hcomp_eq]
    change (etMap (t_Y i j).hom ≫ (e_ov j i).hom ≫ (O j i).ι) (p_ov x_ij) = _
    rw [hx_ij]
    rfl
  have hx_i_in_k : x_i ∈ (e_iso i).hom ⁻¹ᵁ ((U i).ι ⁻¹ᵁ (U k)) := by
    rw [← hp_preimage_O i k]
    change baseChangeFst f (V i) x_i ∈ O i k
    rw [hpx_i, hcond]
    exact v_ik.2
  have hsame_w : (etMap (ιW j) ≫ (etObjMkIso Wh).hom) x_j =
      (etMap (ιW i) ≫ (etObjMkIso Wh).hom) x_i := by
    have hcomm := congrArg (fun m : f.smallEtaleBaseChange.obj (V_ov i j) ⟶ Etale.mk Wh ↦
        (etMap m ≫ (etObjMkIso Wh).hom) x_ij) (ht_X_ιW i j)
    simpa only [etale_comp_map, Category.assoc, Scheme.Hom.comp_apply] using hcomm
  have hx_j_in_k : x_j ∈ (e_iso j).hom ⁻¹ᵁ ((U j).ι ⁻¹ᵁ (U k)) := by
    change ((e_iso j).hom ≫ (U j).ι) x_j ∈ U k
    rw [← hιW_map j, hsame_w, hιW_map i]
    exact hx_i_in_k
  have hpj_in_k : baseChangeFst f (V j) x_j ∈ O j k := by
    rwa [← hp_preimage_O j k] at hx_j_in_k
  rw [hpx_j] at hpj_in_k
  exact hpj_in_k

private lemma glueCocycle_of_local_lifts {X Y WL : Scheme.{u}} (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] {Wh : WL ⟶ X} [Etale Wh]
    {V : WL → Y.Etale}
    (O : ∀ i : WL, WL → (etObj (V i)).Opens)
    (V_ov : WL → WL → Y.Etale)
    (e_ov : ∀ i j : WL, etObj (V_ov i j) ≅ (O i j).toScheme)
    (inc : ∀ i j : WL, V_ov i j ⟶ V i)
    (hinc_map : ∀ i j : WL, etMap (inc i j) = (e_ov i j).hom ≫ (O i j).ι)
    (ιW : ∀ i : WL, f.smallEtaleBaseChange.obj (V i) ⟶ Etale.mk Wh)
    (hιW_open : ∀ i : WL, IsOpenImmersion (etMap (ιW i)))
    (t_X : ∀ i j : WL,
      f.smallEtaleBaseChange.obj (V_ov i j) ≅ f.smallEtaleBaseChange.obj (V_ov j i))
    (t_Y : ∀ i j : WL, V_ov i j ≅ V_ov j i)
    (ht_Y_map : ∀ i j : WL, f.smallEtaleBaseChange.map (t_Y i j).hom = (t_X i j).hom)
    (ht_X_ιW : ∀ i j : WL,
      (t_X i j).hom ≫ f.smallEtaleBaseChange.map (inc j i) ≫ ιW j =
        f.smallEtaleBaseChange.map (inc i j) ≫ ιW i)
    (t' : ∀ i j k : WL, pullback (O i j).ι (O i k).ι ⟶ pullback (O j k).ι (O j i).ι)
    (ht'_fac : ∀ i j k : WL,
      t' i j k ≫ pullback.snd (O j k).ι (O j i).ι =
        pullback.fst (O i j).ι (O i k).ι ≫
          ((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom))
    (i j k : WL) :
    t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _ := by
  let P_hom : ∀ a b c : WL, pullback (O a b).ι (O a c).ι ⟶ Y := fun a b c ↦
    pullback.fst (O a b).ι (O a c).ι ≫ (O a b).ι ≫ etHom (V a)
  have hP_et : ∀ a b c : WL, Etale (P_hom a b c) := fun a b c ↦ by
    have : Etale (etHom (V a)) := (V a).prop
    exact inferInstance
  let P_et : ∀ a b c : WL, Y.Etale := fun a b c ↦
    let _ := hP_et a b c
    Etale.mk (P_hom a b c)
  let e_P : ∀ a b c : WL, etObj (P_et a b c) ≅ pullback (O a b).ι (O a c).ι := fun a b c ↦
    let _ := hP_et a b c
    etObjMkIso (P_hom a b c)
  have he_ov_w : ∀ a b : WL, (e_ov a b).inv ≫ etHom (V_ov a b) = (O a b).ι ≫ etHom (V a) := by
    intro a b
    have hw := etale_hom_w (inc a b)
    rw [hinc_map a b, Category.assoc] at hw
    rw [← hw, Iso.inv_hom_id_assoc]
  have hm_P_w : ∀ a b c : WL,
      ((e_P a b c).hom ≫ pullback.fst (O a b).ι (O a c).ι ≫ (e_ov a b).inv) ≫ etHom (V_ov a b) =
        etHom (P_et a b c) := fun a b c ↦ by
    rw [Category.assoc, Category.assoc, he_ov_w a b]
    let _ := hP_et a b c
    exact etObjMkIso_hom_comp (P_hom a b c)
  let m_P : ∀ a b c : WL, P_et a b c ⟶ V_ov a b := fun a b c ↦
    etaleHomMk ((e_P a b c).hom ≫ pullback.fst (O a b).ι (O a c).ι ≫ (e_ov a b).inv)
      (hm_P_w a b c)
  have ht'_over : ∀ a b c : WL,
      ((e_P a b c).hom ≫ t' a b c ≫ (e_P b c a).inv) ≫ etHom (P_et b c a) =
        etHom (P_et a b c) := by
    intro a b c
    have hw_t : etMap (t_Y a b).hom ≫ (e_ov b a).hom ≫ (O b a).ι ≫ etHom (V b) =
        (e_ov a b).hom ≫ (O a b).ι ≫ etHom (V a) := by
      have h1 : (e_ov b a).hom ≫ (O b a).ι ≫ etHom (V b) = etHom (V_ov b a) := by
        rw [← Category.assoc, ← hinc_map b a, etale_hom_w (inc b a)]
      have h2 : (e_ov a b).hom ≫ (O a b).ι ≫ etHom (V a) = etHom (V_ov a b) := by
        rw [← Category.assoc, ← hinc_map a b, etale_hom_w (inc a b)]
      rw [h1, h2, etale_hom_w (t_Y a b).hom]
    have hP_b : (e_P b c a).inv ≫ etHom (P_et b c a) = P_hom b c a := by
      let _ := hP_et b c a
      exact etObjMkIso_inv_comp (P_hom b c a)
    have hP_a : (e_P a b c).hom ≫ P_hom a b c = etHom (P_et a b c) := by
      let _ := hP_et a b c
      exact etObjMkIso_hom_comp (P_hom a b c)
    rw [Category.assoc, Category.assoc, hP_b]
    dsimp only [P_hom]
    rw [← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc,
      ← Category.assoc (t' a b c), ht'_fac, Category.assoc, Category.assoc, Category.assoc,
      hw_t, Iso.inv_hom_id_assoc]
    exact hP_a
  let t'_Y : ∀ a b c : WL, P_et a b c ⟶ P_et b c a := fun a b c ↦
    etaleHomMk ((e_P a b c).hom ≫ t' a b c ≫ (e_P b c a).inv) (ht'_over a b c)
  let toW : ∀ a b c : WL, f.smallEtaleBaseChange.obj (P_et a b c) ⟶ Etale.mk Wh := fun a b c ↦
    f.smallEtaleBaseChange.map (m_P a b c ≫ inc a b) ≫ ιW a
  have htoW_mono : ∀ a b c : WL, Mono (toW a b c) := fun a b c ↦ by
    have : IsOpenImmersion (etMap (m_P a b c ≫ inc a b)) := by
      rw [etale_comp_map, etaleHomMk_map, hinc_map a b, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc]
      exact MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance
        (MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance inferInstance)
    have : IsOpenImmersion (etMap (f.smallEtaleBaseChange.map (m_P a b c ≫ inc a b))) :=
      isOpenImmersion_smallEtaleBaseChange_map f (m_P a b c ≫ inc a b)
    have : IsOpenImmersion (etMap (ιW a)) := hιW_open a
    have : Mono (etMap (toW a b c)) := by
      rw [etale_comp_map]
      exact mono_comp _ _
    exact ⟨fun {Z} g₁ g₂ hg ↦ etale_forget_hom_ext ((cancel_mono (etMap (toW a b c))).mp
      (by simpa only [etale_comp_map] using congrArg etMap hg))⟩
  have ht'_toW : ∀ a b c : WL,
      f.smallEtaleBaseChange.map (t'_Y a b c) ≫ toW b c a = toW a b c := fun a b c ↦ by
    have h1 : t'_Y a b c ≫ m_P b c a ≫ inc b c =
        m_P a b c ≫ (t_Y a b).hom ≫ inc b a := by
      apply etale_forget_hom_ext
      simp only [etale_comp_map, t'_Y, m_P, etaleHomMk_map, hinc_map, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [← Category.assoc (pullback.fst _ _), pullback.condition, ← Category.assoc (t' a b c),
        ht'_fac]
      simp only [Category.assoc]
    calc f.smallEtaleBaseChange.map (t'_Y a b c) ≫ toW b c a
        = f.smallEtaleBaseChange.map (t'_Y a b c ≫ m_P b c a ≫ inc b c) ≫ ιW b := by
          simp only [toW, Functor.map_comp, Category.assoc]
      _ = f.smallEtaleBaseChange.map (m_P a b c ≫ (t_Y a b).hom ≫ inc b a) ≫ ιW b := by
          rw [h1]
      _ = f.smallEtaleBaseChange.map (m_P a b c) ≫ (t_X a b).hom ≫
            f.smallEtaleBaseChange.map (inc b a) ≫ ιW b := by
          simp only [Functor.map_comp, ht_Y_map, Category.assoc]
      _ = f.smallEtaleBaseChange.map (m_P a b c) ≫
            f.smallEtaleBaseChange.map (inc a b) ≫ ιW a := by
          rw [ht_X_ιW]
      _ = toW a b c := by
          simp only [toW, Functor.map_comp, Category.assoc]
  have hcomp_Y : t'_Y i j k ≫ t'_Y j k i ≫ t'_Y k i j = 𝟙 (P_et i j k) := by
    apply f.smallEtaleBaseChange.map_injective
    let _ := htoW_mono i j k
    refine (cancel_mono (toW i j k)).mp ?_
    rw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
      ht'_toW k i j, ht'_toW j k i, ht'_toW i j k]
  have hleft := congrArg etMap hcomp_Y
  simp only [etale_comp_map, etale_id_map, t'_Y, etaleHomMk_map, Category.assoc,
    Iso.inv_hom_id_assoc] at hleft
  have hconj := congrArg (fun m ↦ (e_P i j k).inv ≫ m ≫ (e_P i j k).hom) hleft
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Category.id_comp] using hconj

private lemma glueIso_of_glueData {X Y WL : Scheme.{u}} (f : X ⟶ Y)
    {Wh : WL ⟶ X} [Etale Wh]
    {U : WL → WL.Opens} (hU_mem : ∀ w : WL, w ∈ U w)
    {V : WL → Y.Etale}
    (e_iso : ∀ i : WL, etObj (f.smallEtaleBaseChange.obj (V i)) ≅ (U i).toScheme)
    (O : ∀ i : WL, WL → (etObj (V i)).Opens)
    (hf_id : ∀ i : WL, IsIso (O i i).ι)
    (V_ov : WL → WL → Y.Etale)
    (e_ov : ∀ i j : WL, etObj (V_ov i j) ≅ (O i j).toScheme)
    (inc : ∀ i j : WL, V_ov i j ⟶ V i)
    (hinc_map : ∀ i j : WL, etMap (inc i j) = (e_ov i j).hom ≫ (O i j).ι)
    (ιW : ∀ i : WL, f.smallEtaleBaseChange.obj (V i) ⟶ Etale.mk Wh)
    (hιW_map : ∀ i : WL, etMap (ιW i) ≫ (etObjMkIso Wh).hom = (e_iso i).hom ≫ (U i).ι)
    (γ_iso : ∀ i j : WL, etObj (f.smallEtaleBaseChange.obj (V_ov i j)) ≅ (U i ⊓ U j).toScheme)
    (hγ_ιW : ∀ i j : WL,
      (γ_iso i j).hom ≫ (U i ⊓ U j).ι =
        etMap (f.smallEtaleBaseChange.map (inc i j)) ≫ (e_iso i).hom ≫ (U i).ι)
    (t_X : ∀ i j : WL,
      f.smallEtaleBaseChange.obj (V_ov i j) ≅ f.smallEtaleBaseChange.obj (V_ov j i))
    (t_Y : ∀ i j : WL, V_ov i j ≅ V_ov j i)
    (ht_Y_map : ∀ i j : WL, f.smallEtaleBaseChange.map (t_Y i j).hom = (t_X i j).hom)
    (ht_Y_id : ∀ i : WL, (t_Y i i).hom = 𝟙 (V_ov i i))
    (ht_X_ιW : ∀ i j : WL,
      (t_X i j).hom ≫ f.smallEtaleBaseChange.map (inc j i) ≫ ιW j =
        f.smallEtaleBaseChange.map (inc i j) ≫ ιW i)
    (t' : ∀ i j k : WL, pullback (O i j).ι (O i k).ι ⟶ pullback (O j k).ι (O j i).ι)
    (ht'_fac : ∀ i j k : WL,
      t' i j k ≫ pullback.snd (O j k).ι (O j i).ι =
        pullback.fst (O i j).ι (O i k).ι ≫
          ((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom))
    (hcocycle : ∀ i j k : WL, t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _) :
    ∃ V_tot : Y.Etale, Nonempty (f.smallEtaleBaseChange.obj V_tot ≅ Etale.mk Wh) := by
  let t_O : ∀ i j : WL, (O i j).toScheme ⟶ (O j i).toScheme := fun i j ↦
    (e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom
  let D : Scheme.GlueData.{u} := {
    J := WL
    U := fun i ↦ etObj (V i)
    V := fun p ↦ (O p.1 p.2).toScheme
    f := fun i j ↦ (O i j).ι
    f_open := fun _ _ ↦ inferInstance
    f_id := hf_id
    t := t_O
    t_id := fun i ↦ by
      dsimp only [t_O]
      rw [ht_Y_id, etale_id_map, Category.id_comp, Iso.inv_hom_id]
    t' := t'
    t_fac := ht'_fac
    cocycle := hcocycle
  }
  have hp_compat : ∀ i j : WL, D.f i j ≫ etHom (V i) = (D.t i j ≫ D.f j i) ≫ etHom (V j) := by
    intro i j
    have h1 : (e_ov j i).hom ≫ (O j i).ι ≫ etHom (V j) = etHom (V_ov j i) := by
      rw [← Category.assoc, ← hinc_map j i, etale_hom_w (inc j i)]
    have h2 : (e_ov i j).hom ≫ (O i j).ι ≫ etHom (V i) = etHom (V_ov i j) := by
      rw [← Category.assoc, ← hinc_map i j, etale_hom_w (inc i j)]
    change (O i j).ι ≫ etHom (V i) =
      (((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom) ≫ (O j i).ι) ≫ etHom (V j)
    rw [Category.assoc, Category.assoc, Category.assoc, h1, etale_hom_w (t_Y i j).hom, ← h2,
      Iso.inv_hom_id_assoc]
  let p_glued : D.glued ⟶ Y := glueDataDesc D Y (fun i ↦ etHom (V i)) hp_compat
  have hp_glued_ι : ∀ i : WL, D.ι i ≫ p_glued = etHom (V i) := fun i ↦
    glueData_ι_desc D Y (fun i ↦ etHom (V i)) hp_compat i
  have het_glued : Etale p_glued :=
    etale_of_openCover p_glued D.openCover fun i ↦ by
      let j : WL := i
      change Etale (D.ι j ≫ p_glued)
      rw [hp_glued_ι j]
      exact (V j).prop
  let V_tot : Y.Etale := Etale.mk p_glued
  let ιY : ∀ i : WL, V i ⟶ V_tot := fun i ↦ etaleHomMkTarget p_glued (D.ι i) (hp_glued_ι i)
  have hιY_map : ∀ i : WL, etMap (ιY i) ≫ (etObjMkIso p_glued).hom = D.ι i :=
    fun i ↦ etaleHomMkTarget_map p_glued (D.ι i) (hp_glued_ι i)
  have hglue_Y : ∀ i j : WL, (t_Y i j).hom ≫ inc j i ≫ ιY j = inc i j ≫ ιY i := fun i j ↦
    etale_forget_hom_ext (by
      apply (cancel_mono (etObjMkIso p_glued).hom).mp
      simp only [etale_comp_map, Category.assoc, hιY_map, hinc_map]
      have hg := D.glue_condition i j
      change ((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom) ≫ (O j i).ι ≫ D.ι j =
        (O i j).ι ≫ D.ι i at hg
      have hg' := congrArg (fun m ↦ (e_ov i j).hom ≫ m) hg
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hg')
  let Z_tot : X.Etale := f.smallEtaleBaseChange.obj V_tot
  let 𝒰W : WL.OpenCover := {
    I₀ := WL
    X := fun i ↦ (U i).toScheme
    f := fun i ↦ (U i).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun w ↦ ⟨w, ⟨w, hU_mem w⟩, rfl⟩, inferInstance⟩
  }
  let ψ_comp : ∀ i : WL, (U i).toScheme ⟶ etObj Z_tot := fun i ↦
    (e_iso i).inv ≫ etMap (f.smallEtaleBaseChange.map (ιY i))
  have hψ_compat : ∀ i j : WL,
      pullback.fst (U i).ι (U j).ι ≫ ψ_comp i = pullback.snd (U i).ι (U j).ι ≫ ψ_comp j := by
    intro i j
    have hrange_U : ∀ s : PullbackCone (U i).ι (U j).ι,
        Set.range (s.fst ≫ (U i).ι) ⊆ Set.range (U i ⊓ U j).ι := fun s ↦ by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨(s.fst x).2, ?_⟩
      change (s.fst ≫ (U i).ι) x ∈ U j
      rw [s.condition]
      exact (s.snd x).2
    have hpb_U : IsPullback (WL.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
        (WL.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (U i).ι (U j).ι := by
      refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ IsOpenImmersion.lift (U i ⊓ U j).ι (s.fst ≫ (U i).ι) (hrange_U s)) ?_ ?_ ?_⟩⟩
      · intro s
        apply (cancel_mono (U i).ι).mp
        rw [Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
      · intro s
        apply (cancel_mono (U j).ι).mp
        rw [Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, s.condition]
      · intro s m hm₁ _
        apply (cancel_mono (U i ⊓ U j).ι).mp
        rw [IsOpenImmersion.lift_fac, ← Scheme.homOfLE_ι WL (inf_le_left : U i ⊓ U j ≤ U i),
          ← Category.assoc, hm₁]
    have hleft_eq : (γ_iso i j).hom ≫ WL.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) =
        etMap (f.smallEtaleBaseChange.map (inc i j)) ≫ (e_iso i).hom := by
      apply (cancel_mono (U i).ι).mp
      rw [Category.assoc, Scheme.homOfLE_ι, hγ_ιW, Category.assoc]
    have hright_eq : (γ_iso i j).hom ≫ WL.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) =
        etMap (t_X i j).hom ≫ etMap (f.smallEtaleBaseChange.map (inc j i)) ≫ (e_iso j).hom := by
      apply (cancel_mono (U j).ι).mp
      rw [Category.assoc, Scheme.homOfLE_ι, hγ_ιW, Category.assoc]
      have hcomm := congrArg (fun m ↦ etMap m ≫ (etObjMkIso Wh).hom) (ht_X_ιW i j)
      simpa only [etale_comp_map, Category.assoc, hιW_map] using hcomm.symm
    apply (cancel_epi ((γ_iso i j).hom ≫ hpb_U.isoPullback.hom)).mp
    rw [Category.assoc, hpb_U.isoPullback_hom_fst_assoc, Category.assoc,
      hpb_U.isoPullback_hom_snd_assoc]
    dsimp only [ψ_comp]
    rw [← Category.assoc (γ_iso i j).hom, hleft_eq, ← Category.assoc (γ_iso i j).hom, hright_eq,
      Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← ht_Y_map i j]
    have hgl := congrArg etMap (congrArg f.smallEtaleBaseChange.map (hglue_Y i j))
    simpa only [Functor.map_comp, etale_comp_map, Category.assoc] using hgl.symm
  let ψ_left : WL ⟶ etObj Z_tot := 𝒰W.glueMorphisms ψ_comp hψ_compat
  have hψ_ι : ∀ i : WL, (U i).ι ≫ ψ_left = ψ_comp i := fun i ↦
    𝒰W.ι_glueMorphisms ψ_comp hψ_compat i
  have hιY_open : ∀ i : WL, IsOpenImmersion (etMap (ιY i)) := fun i ↦ by
    have : IsOpenImmersion (D.ι i) := D.ι_isOpenImmersion i
    have : IsOpenImmersion (etMap (ιY i) ≫ (etObjMkIso p_glued).hom) := by
      rw [hιY_map]; exact this
    exact IsOpenImmersion.of_comp (etMap (ιY i)) (etObjMkIso p_glued).hom
  let 𝒰Z : (etObj Z_tot).OpenCover := {
    I₀ := WL
    X := fun i ↦ etObj (f.smallEtaleBaseChange.obj (V i))
    f := fun i ↦ etMap (f.smallEtaleBaseChange.map (ιY i))
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun z ↦ ?_, fun i ↦
        let _ := hιY_open i
        isOpenImmersion_smallEtaleBaseChange_map f (ιY i)⟩
      obtain ⟨i, v, hv⟩ :=
        D.ι_jointly_surjective ((etObjMkIso p_glued).hom (baseChangeFst f V_tot z))
      have hpb_i := isPullback_smallEtaleBaseChange_map f (ιY i)
      obtain ⟨z', -, hz'⟩ := exists_preimage_of_isPullback hpb_i v z (by
        apply (etObjMkIso p_glued).hom.isOpenEmbedding.injective
        change (etMap (ιY i) ≫ (etObjMkIso p_glued).hom) v = _
        rw [hιY_map]; exact hv)
      exact ⟨i, z', hz'⟩
  }
  let φ_comp : ∀ i : WL, etObj (f.smallEtaleBaseChange.obj (V i)) ⟶ WL := fun i ↦
    etMap (ιW i) ≫ (etObjMkIso Wh).hom
  have hφ_compat : ∀ i j : WL,
      pullback.fst (etMap (f.smallEtaleBaseChange.map (ιY i)))
          (etMap (f.smallEtaleBaseChange.map (ιY j))) ≫ φ_comp i =
        pullback.snd (etMap (f.smallEtaleBaseChange.map (ιY i)))
          (etMap (f.smallEtaleBaseChange.map (ιY j))) ≫ φ_comp j := by
    intro i j
    have hpb_D : IsPullback (D.f i j) (D.t i j ≫ D.f j i) (D.ι i) (D.ι j) :=
      ⟨⟨(D.glue_condition i j).symm⟩, ⟨D.vPullbackConeIsLimit i j⟩⟩
    have hpb_Y : IsPullback (etMap (inc i j)) (etMap ((t_Y i j).hom ≫ inc j i))
        (etMap (ιY i)) (etMap (ιY j)) := by
      refine IsPullback.of_iso hpb_D (e_ov i j).symm
        (Iso.refl (etObj (V i))) (Iso.refl (etObj (V j))) (etObjMkIso p_glued).symm ?_ ?_ ?_ ?_
      · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, hinc_map, Iso.inv_hom_id_assoc]
      · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, etale_comp_map, hinc_map]
        dsimp only [D, t_O]
        rw [Category.assoc, Category.assoc]
      · rw [Iso.refl_hom, Iso.symm_hom, Category.id_comp]
        rw [← hιY_map i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · rw [Iso.refl_hom, Iso.symm_hom, Category.id_comp]
        rw [← hιY_map j, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hpb_X := isPullback_smallEtaleBaseChange_of_isPullback f hpb_Y
    apply (cancel_epi hpb_X.isoPullback.hom).mp
    rw [hpb_X.isoPullback_hom_fst_assoc, hpb_X.isoPullback_hom_snd_assoc]
    have hcomm := congrArg (fun m ↦ etMap m ≫ (etObjMkIso Wh).hom) (ht_X_ιW i j)
    simpa only [φ_comp, Functor.map_comp, ht_Y_map, etale_comp_map, Category.assoc] using hcomm.symm
  let φ_left : etObj Z_tot ⟶ WL := 𝒰Z.glueMorphisms φ_comp hφ_compat
  have hφ_ι : ∀ i : WL, etMap (f.smallEtaleBaseChange.map (ιY i)) ≫ φ_left = φ_comp i :=
    fun i ↦ 𝒰Z.ι_glueMorphisms φ_comp hφ_compat i
  have hφψ : φ_left ≫ ψ_left = 𝟙 (etObj Z_tot) := by
    refine 𝒰Z.hom_ext _ _ fun i ↦ ?_
    change etMap (f.smallEtaleBaseChange.map (ιY i)) ≫ φ_left ≫ ψ_left =
      etMap (f.smallEtaleBaseChange.map (ιY i)) ≫ 𝟙 (etObj Z_tot)
    rw [← Category.assoc, hφ_ι]
    dsimp only [φ_comp]
    rw [hιW_map i, Category.assoc, hψ_ι, Category.comp_id]
    dsimp only [ψ_comp]
    rw [Iso.hom_inv_id_assoc]
  have hψφ : ψ_left ≫ φ_left = 𝟙 WL := by
    refine 𝒰W.hom_ext _ _ fun i ↦ ?_
    change (U i).ι ≫ ψ_left ≫ φ_left = (U i).ι ≫ 𝟙 WL
    rw [← Category.assoc, hψ_ι, Category.comp_id]
    dsimp only [ψ_comp]
    rw [Category.assoc, hφ_ι]
    dsimp only [φ_comp]
    rw [hιW_map i, Iso.inv_hom_id_assoc]
  have hφ_over : φ_left ≫ Wh = etHom Z_tot := by
    refine 𝒰Z.hom_ext _ _ fun i ↦ ?_
    change etMap (f.smallEtaleBaseChange.map (ιY i)) ≫ φ_left ≫ Wh =
      etMap (f.smallEtaleBaseChange.map (ιY i)) ≫ etHom Z_tot
    rw [← Category.assoc, hφ_ι, baseChange_map_comp_snd]
    dsimp only [φ_comp]
    rw [Category.assoc, etObjMkIso_hom_comp]
    exact etale_hom_w (ιW i)
  exact ⟨V_tot, ⟨etaleIsoMkTarget Wh ⟨φ_left, ψ_left, hφψ, hψφ⟩ hφ_over⟩⟩

/-- **Zariski gluing of local étale lifts along a universal homeomorphism.**
If `f : X ⟶ Y` is a universal homeomorphism and every point of an étale `X`-scheme `Wh : WL ⟶ X`
has an open neighborhood `U ⊆ WL` such that `U ⟶ X` lifts along `f`, then `Wh` itself lifts
along `f`. -/
theorem exists_smallEtaleBaseChange_iso_of_local_lifts {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] {WL : Scheme.{u}} (Wh : WL ⟶ X) [Etale Wh]
    (hloc : ∀ w : WL,
      ∃ (U : WL.Opens) (_ : w ∈ U) (V : Y.Etale),
        Nonempty (f.smallEtaleBaseChange.obj V ≅ Etale.mk (U.ι ≫ Wh))) :
    ∃ V : Y.Etale, Nonempty (f.smallEtaleBaseChange.obj V ≅ Etale.mk Wh) := by
  classical
  choose U hU_mem V he_non using hloc
  let e : ∀ i : WL, f.smallEtaleBaseChange.obj (V i) ≅ Etale.mk ((U i).ι ≫ Wh) :=
    fun i ↦ Classical.choice (he_non i)
  let e_iso : ∀ i : WL, etObj (f.smallEtaleBaseChange.obj (V i)) ≅ (U i).toScheme := fun i ↦
    Comma.leftIso ((Etale.forget X).mapIso (e i)) ≪≫ etObjMkIso ((U i).ι ≫ Wh)
  have he_hom_w : ∀ i : WL, (e_iso i).hom ≫ ((U i).ι ≫ Wh) =
      etHom (f.smallEtaleBaseChange.obj (V i)) := fun i ↦ by
    dsimp only [e_iso, Iso.trans_hom]
    rw [Category.assoc, etObjMkIso_hom_comp]
    exact etale_hom_w (e i).hom
  let p : ∀ i : WL, etObj (f.smallEtaleBaseChange.obj (V i)) ⟶ etObj (V i) :=
    fun i ↦ baseChangeFst f (V i)
  have hp_uh : ∀ i : WL, IsUniversalHomeomorphism (p i) := fun i ↦
    MorphismProperty.of_isPullback (isPullback_baseChangeFst f (V i)).flip inferInstance
  let h : ∀ i : WL, etObj (f.smallEtaleBaseChange.obj (V i)) ≃ₜ etObj (V i) :=
    fun i ↦
      let _ := hp_uh i
      IsUniversalHomeomorphism.homeomorph (p i)
  let ιW : ∀ i : WL, f.smallEtaleBaseChange.obj (V i) ⟶ Etale.mk Wh := fun i ↦
    etaleHomMkTarget Wh ((e_iso i).hom ≫ (U i).ι) ((Category.assoc _ _ _).trans (he_hom_w i))
  have hιW_map : ∀ i : WL, etMap (ιW i) ≫ (etObjMkIso Wh).hom = (e_iso i).hom ≫ (U i).ι :=
    fun i ↦ etaleHomMkTarget_map _ _ _
  have hιW_open : ∀ i : WL, IsOpenImmersion (etMap (ιW i)) := fun i ↦ by
    have : IsOpenImmersion (etMap (ιW i) ≫ (etObjMkIso Wh).hom) := by
      rw [hιW_map i]
      exact MorphismProperty.comp_mem @IsOpenImmersion (e_iso i).hom (U i).ι
        inferInstance inferInstance
    exact IsOpenImmersion.of_comp (etMap (ιW i)) (etObjMkIso Wh).hom
  let O_pull : ∀ i : WL, WL → (etObj (f.smallEtaleBaseChange.obj (V i))).Opens := fun i j ↦
    (e_iso i).hom ⁻¹ᵁ ((U i).ι ⁻¹ᵁ (U j))
  let O : ∀ i : WL, WL → (etObj (V i)).Opens := fun i j ↦
    ⟨(h i).symm ⁻¹' (O_pull i j : Set _), (O_pull i j).2.preimage (h i).symm.continuous⟩
  have hp_preimage_O : ∀ i j : WL, baseChangeFst f (V i) ⁻¹ᵁ O i j = O_pull i j := fun i j ↦ by
    ext x
    let _ := hp_uh i
    change (h i).symm (p i x) ∈ (O_pull i j : Set _) ↔ x ∈ (O_pull i j : Set _)
    simp only [h, IsUniversalHomeomorphism.homeomorph_symm_apply_apply]
  let V_ov : WL → WL → Y.Etale := fun i j ↦
    let _ : Etale (etHom (V i)) := (V i).prop
    Etale.mk ((O i j).ι ≫ etHom (V i))
  let e_ov : ∀ i j : WL, etObj (V_ov i j) ≅ (O i j).toScheme := fun i j ↦
    let _ : Etale (etHom (V i)) := (V i).prop
    etObjMkIso ((O i j).ι ≫ etHom (V i))
  let inc : ∀ i j : WL, V_ov i j ⟶ V i := fun i j ↦
    etaleHomMk ((e_ov i j).hom ≫ (O i j).ι) (by
      rw [Category.assoc]
      let _ : Etale (etHom (V i)) := (V i).prop
      exact etObjMkIso_hom_comp ((O i j).ι ≫ etHom (V i)))
  have hinc_map : ∀ i j : WL, etMap (inc i j) = (e_ov i j).hom ≫ (O i j).ι :=
    fun i j ↦ etaleHomMk_map _ _
  have hpb_ov : ∀ i j : WL,
      IsPullback (p i ∣_ O i j) ((p i ⁻¹ᵁ O i j).ι ≫ etHom (f.smallEtaleBaseChange.obj (V i)))
        ((O i j).ι ≫ etHom (V i)) f := fun i j ↦
    (isPullback_morphismRestrict (p i) (O i j)).paste_vert (isPullback_baseChangeFst f (V i))
  have hpb_ov' : ∀ i j : WL,
      IsPullback ((p i ∣_ O i j) ≫ (e_ov i j).inv)
        ((p i ⁻¹ᵁ O i j).ι ≫ etHom (f.smallEtaleBaseChange.obj (V i)))
        (etHom (V_ov i j)) f := fun i j ↦
    IsPullback.of_iso (hpb_ov i j) (Iso.refl _) (e_ov i j).symm (Iso.refl X) (Iso.refl Y)
      (by rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom]) (by simp)
      (by
        rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
        let _ : Etale (etHom (V i)) := (V i).prop
        exact (etObjMkIso_inv_comp ((O i j).ι ≫ etHom (V i))).symm)
      (by simp)
  let α_left : ∀ i j : WL, etObj (f.smallEtaleBaseChange.obj (V_ov i j)) ≅
      (p i ⁻¹ᵁ O i j).toScheme := fun i j ↦
    (baseChangeLeftIso f (V_ov i j)) ≪≫ (hpb_ov' i j).isoPullback.symm
  have hα_inc : ∀ i j : WL,
      (α_left i j).inv ≫ etMap (f.smallEtaleBaseChange.map (inc i j)) = (p i ⁻¹ᵁ O i j).ι := by
    intro i j
    refine (isPullback_baseChangeFst f (V i)).hom_ext ?_ ?_
    · rw [Category.assoc, baseChange_map_comp_fst, hinc_map]
      dsimp only [α_left, Iso.trans_inv, Iso.symm_inv, baseChangeFst]
      rw [Category.assoc, ← Category.assoc (baseChangeLeftIso f (V_ov i j)).inv,
        Iso.inv_hom_id_assoc, (hpb_ov' i j).isoPullback_hom_fst_assoc, Category.assoc,
        Iso.inv_hom_id_assoc, morphismRestrict_ι]
      rfl
    · rw [Category.assoc, baseChange_map_comp_snd]
      dsimp only [α_left, Iso.trans_inv, Iso.symm_inv]
      have h2 : (baseChangeLeftIso f (V_ov i j)).inv ≫
            etHom (f.smallEtaleBaseChange.obj (V_ov i j)) =
          pullback.snd (etHom (V_ov i j)) f := by
        rw [← baseChangeLeftIso_hom_snd, Iso.inv_hom_id_assoc]
      rw [Category.assoc, h2]
      exact (hpb_ov' i j).isoPullback_hom_snd
  let β_hom : ∀ i j : WL, (p i ⁻¹ᵁ O i j).toScheme ⟶ (U i ⊓ U j).toScheme := fun i j ↦
    IsOpenImmersion.lift (U i ⊓ U j).ι ((p i ⁻¹ᵁ O i j).ι ≫ (e_iso i).hom ≫ (U i).ι) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨((e_iso i).hom ((p i ⁻¹ᵁ O i j).ι x)).2, ?_⟩
      have hx : (p i ⁻¹ᵁ O i j).ι x ∈ O_pull i j := by
        rw [← hp_preimage_O i j]
        exact x.2
      exact hx)
  have hβ_comp : ∀ i j : WL, β_hom i j ≫ (U i ⊓ U j).ι =
      (p i ⁻¹ᵁ O i j).ι ≫ (e_iso i).hom ≫ (U i).ι := fun i j ↦
    IsOpenImmersion.lift_fac _ _ _
  have hβ_iso : ∀ i j : WL, IsIso (β_hom i j) := fun i j ↦
    glueOverlap_beta_isIso f e_iso O hp_preimage_O i j (β_hom i j) (hβ_comp i j)
  let γ_iso : ∀ i j : WL, etObj (f.smallEtaleBaseChange.obj (V_ov i j)) ≅ (U i ⊓ U j).toScheme :=
    fun i j ↦
      let _ := hβ_iso i j
      α_left i j ≪≫ asIso (β_hom i j)
  have hγ_over : ∀ i j : WL, (γ_iso i j).hom ≫ ((U i ⊓ U j).ι ≫ Wh) =
      etHom (f.smallEtaleBaseChange.obj (V_ov i j)) := fun i j ↦ by
    dsimp only [γ_iso, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, ← Category.assoc (β_hom i j), hβ_comp, Category.assoc, Category.assoc,
      he_hom_w i]
    dsimp only [α_left, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, (hpb_ov' i j).isoPullback_inv_snd, baseChangeLeftIso_hom_snd]
  let γ : ∀ i j : WL, f.smallEtaleBaseChange.obj (V_ov i j) ≅
      Etale.mk ((U i ⊓ U j).ι ≫ Wh) := fun i j ↦
    etaleIsoMkTarget ((U i ⊓ U j).ι ≫ Wh) (γ_iso i j) (hγ_over i j)
  have hγ_ιW : ∀ i j : WL,
      (γ_iso i j).hom ≫ (U i ⊓ U j).ι =
        etMap (f.smallEtaleBaseChange.map (inc i j)) ≫ (e_iso i).hom ≫ (U i).ι := by
    intro i j
    have h1 : (α_left i j).hom ≫ (p i ⁻¹ᵁ O i j).ι =
        etMap (f.smallEtaleBaseChange.map (inc i j)) := by
      rw [← hα_inc i j, Iso.hom_inv_id_assoc]
    dsimp only [γ_iso, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, hβ_comp, ← Category.assoc, h1]
  let symm_inf : ∀ i j : WL,
      Etale.mk ((U i ⊓ U j).ι ≫ Wh) ≅ Etale.mk ((U j ⊓ U i).ι ≫ Wh) := fun i j ↦
    etaleIsoMkTarget ((U j ⊓ U i).ι ≫ Wh)
      (etObjMkIso ((U i ⊓ U j).ι ≫ Wh) ≪≫ WL.isoOfEq (inf_comm (U i) (U j))) (by
        rw [Iso.trans_hom, Category.assoc, ← Category.assoc (WL.isoOfEq _).hom,
          Scheme.isoOfEq_hom_ι, etObjMkIso_hom_comp])
  let t_X : ∀ i j : WL,
      f.smallEtaleBaseChange.obj (V_ov i j) ≅ f.smallEtaleBaseChange.obj (V_ov j i) :=
    fun i j ↦ γ i j ≪≫ symm_inf i j ≪≫ (γ j i).symm
  have ht_X_ιW : ∀ i j : WL,
      (t_X i j).hom ≫ f.smallEtaleBaseChange.map (inc j i) ≫ ιW j =
        f.smallEtaleBaseChange.map (inc i j) ≫ ιW i := fun i j ↦ by
    apply etale_forget_hom_ext
    apply (cancel_mono (etObjMkIso Wh).hom).mp
    simp only [t_X, Iso.trans_hom, Iso.symm_hom, etale_comp_map, Category.assoc, hιW_map]
    rw [← hγ_ιW j i, ← hγ_ιW i j]
    have hγ_inv : etMap (γ j i).inv ≫ (γ_iso j i).hom = (etObjMkIso ((U j ⊓ U i).ι ≫ Wh)).hom := by
      have h1 := etaleIsoMkTarget_hom_map ((U j ⊓ U i).ι ≫ Wh) (γ_iso j i) (hγ_over j i)
      have h2 := congrArg (fun m ↦ etMap (γ j i).inv ≫ m) h1
      have hinv : etMap (γ j i).inv ≫ etMap (γ j i).hom = 𝟙 _ := by
        rw [← etale_comp_map, (γ j i).inv_hom_id, etale_id_map]
      rw [← Category.assoc, hinv, Category.id_comp] at h2
      exact h2.symm
    rw [← Category.assoc (etMap (γ j i).inv), hγ_inv, ← Category.assoc (etMap (symm_inf i j).hom),
      etaleIsoMkTarget_hom_map, Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
      ← Category.assoc (etMap (γ i j).hom), etaleIsoMkTarget_hom_map]
  let t_Y : ∀ i j : WL, V_ov i j ≅ V_ov j i :=
    fun i j ↦ f.smallEtaleBaseChange.preimageIso (t_X i j)
  have ht_Y_map : ∀ i j : WL, f.smallEtaleBaseChange.map (t_Y i j).hom = (t_X i j).hom :=
    fun i j ↦ f.smallEtaleBaseChange.map_preimage _
  have ht_Y_id : ∀ i : WL, (t_Y i i).hom = 𝟙 (V_ov i i) := fun i ↦ by
    apply f.smallEtaleBaseChange.map_injective
    rw [ht_Y_map, CategoryTheory.Functor.map_id]
    have hsymm_id : (symm_inf i i).hom = 𝟙 _ := by
      apply etale_forget_hom_ext
      apply (cancel_mono ((etObjMkIso ((U i ⊓ U i).ι ≫ Wh)).hom ≫ (U i ⊓ U i).ι)).mp
      rw [← Category.assoc, etaleIsoMkTarget_hom_map, Iso.trans_hom, Category.assoc,
        Scheme.isoOfEq_hom_ι, etale_id_map, Category.id_comp]
    dsimp only [t_X, Iso.trans_hom, Iso.symm_hom]
    rw [hsymm_id, Category.id_comp, Iso.hom_inv_id]
  have hf_id : ∀ i : WL, IsIso (O i i).ι := fun i ↦ by
    refine isIso_of_isOpenImmersion_of_surjective (O i i).ι fun v ↦ ?_
    exact ⟨⟨v, ((e_iso i).hom ((h i).symm v)).2⟩, rfl⟩
  have hrange_t' : ∀ i j k : WL,
      Set.range (pullback.fst (O i j).ι (O i k).ι ≫
          ((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom) ≫ (O j i).ι) ⊆
        Set.range (O j k).ι := fun i j k ↦
    glueOverlap_range_subset f e_iso O hp_preimage_O V_ov e_ov inc hinc_map ιW hιW_map
      t_X t_Y ht_Y_map ht_X_ιW i j k
  let t' : ∀ i j k : WL,
      pullback (O i j).ι (O i k).ι ⟶ pullback (O j k).ι (O j i).ι := fun i j k ↦
    pullback.lift
      (IsOpenImmersion.lift (O j k).ι
        (pullback.fst (O i j).ι (O i k).ι ≫
          ((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom) ≫ (O j i).ι)
        (hrange_t' i j k))
      (pullback.fst (O i j).ι (O i k).ι ≫
        ((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom))
      (by rw [IsOpenImmersion.lift_fac]; simp only [Category.assoc])
  have ht'_fac : ∀ i j k : WL,
      t' i j k ≫ pullback.snd (O j k).ι (O j i).ι =
        pullback.fst (O i j).ι (O i k).ι ≫
          ((e_ov i j).inv ≫ etMap (t_Y i j).hom ≫ (e_ov j i).hom) :=
    fun i j k ↦ pullback.lift_snd _ _ _
  have hcocycle : ∀ i j k : WL, t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _ := fun i j k ↦
    glueCocycle_of_local_lifts f O V_ov e_ov inc hinc_map ιW hιW_open t_X t_Y
      ht_Y_map ht_X_ιW t' ht'_fac i j k
  exact glueIso_of_glueData f hU_mem e_iso O hf_id V_ov e_ov inc hinc_map ιW hιW_map
    γ_iso hγ_ιW t_X t_Y ht_Y_map ht_Y_id ht_X_ιW t' ht'_fac hcocycle

/-- **Essential surjectivity of `f.smallEtaleBaseChange` from local lifts.** -/
theorem essSurj_smallEtaleBaseChange_of_local_lifts {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsUniversalHomeomorphism f]
    (hloc : ∀ (WL : Scheme.{u}) (Wh : WL ⟶ X) [Etale Wh] (w : WL),
      ∃ (U : WL.Opens) (_ : w ∈ U) (V : Y.Etale),
        Nonempty (f.smallEtaleBaseChange.obj V ≅ Etale.mk (U.ι ≫ Wh))) :
    f.smallEtaleBaseChange.EssSurj := by
  refine ⟨fun W ↦ ?_⟩
  have : Etale (etHom W) := W.prop
  obtain ⟨V, ⟨e⟩⟩ :=
    exists_smallEtaleBaseChange_iso_of_local_lifts f (etHom W) (hloc (etObj W) (etHom W))
  exact ⟨V, ⟨e ≪≫ etaleIsoMk (etObjMkIso (etHom W)) (etObjMkIso_hom_comp (etHom W))⟩⟩

end ZariskiGluing

/-! ### 3. Reduction to Affine Universal Homeomorphisms and Thickenings -/

section AffineAndThickening

/-- **Affine chart reduction for essential surjectivity.**
To show `f.smallEtaleBaseChange.EssSurj` for a universal homeomorphism `f : X ⟶ Y`, it suffices to
lift affine étale schemes over `Spec Γ(X, f ⁻¹ᵁ U)` along `Spec.map (f.app U)` for every affine
open `U ⊆ Y`. -/
theorem essSurj_smallEtaleBaseChange_of_affine_lifts {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsUniversalHomeomorphism f]
    (haff : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (B : CommRingCat.{u})
      (p₀ : Spec B ⟶ Spec Γ(X, f ⁻¹ᵁ U)) (_ : Etale p₀),
      ∃ V : (Spec Γ(Y, U)).Etale,
        Nonempty ((Spec.map (f.app U)).smallEtaleBaseChange.obj V ≅ Etale.mk p₀)) :
    f.smallEtaleBaseChange.EssSurj := by
  refine essSurj_smallEtaleBaseChange_of_local_lifts f fun WL Wh _ w ↦ ?_
  obtain ⟨U, hU, hwU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := f (Wh w)) (U := ⊤) trivial
  have hU₀ : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  obtain ⟨VW, hVW, hwVW, hVW_sub⟩ :=
    exists_isAffineOpen_mem_and_subset (x := w) (U := Wh ⁻¹ᵁ (f ⁻¹ᵁ U)) hwU
  let p₀ : Spec Γ(WL, VW) ⟶ Spec Γ(X, f ⁻¹ᵁ U) :=
    hVW.isoSpec.inv ≫ Wh.resLE (f ⁻¹ᵁ U) VW hVW_sub ≫ hU₀.isoSpec.hom
  have : Etale (Wh.resLE (f ⁻¹ᵁ U) VW hVW_sub) := etale_resLE Wh hVW_sub
  have : Etale hVW.isoSpec.inv := inferInstance
  have : Etale hU₀.isoSpec.hom := inferInstance
  have hp₀_et : Etale p₀ := inferInstance
  obtain ⟨V, ⟨eV⟩⟩ := haff U hU Γ(WL, VW) p₀ hp₀_et
  have : Etale (etHom V) := V.prop
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  let VY : Y.Etale := Etale.mk (etHom V ≫ hU.fromSpec)
  have hsq_nat : (f ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (f.app U) = (f ∣_ U) ≫ U.toSpecΓ :=
    Scheme.Opens.toSpecΓ_naturality f U
  have hpb_fromSpec : IsPullback (Spec.map (f.app U)) hU₀.fromSpec hU.fromSpec f :=
    IsPullback.of_iso (isPullback_morphismRestrict f U) hU₀.isoSpec hU.isoSpec
      (Iso.refl X) (Iso.refl Y) hsq_nat.symm
      ((Category.comp_id _).trans hU₀.isoSpec_hom_fromSpec.symm)
      ((Category.comp_id _).trans hU.isoSpec_hom_fromSpec.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hpb_tot : IsPullback (baseChangeFst (Spec.map (f.app U)) V)
      (etHom ((Spec.map (f.app U)).smallEtaleBaseChange.obj V) ≫ hU₀.fromSpec)
      (etHom V ≫ hU.fromSpec) f :=
    (isPullback_baseChangeFst (Spec.map (f.app U)) V).paste_vert hpb_fromSpec
  let eV_left : etObj ((Spec.map (f.app U)).smallEtaleBaseChange.obj V) ≅ Spec Γ(WL, VW) :=
    Comma.leftIso ((Etale.forget _).mapIso eV) ≪≫ etObjMkIso p₀
  let e_pb : pullback (etHom V ≫ hU.fromSpec) f ≅ VW.toScheme :=
    hpb_tot.isoPullback.symm ≪≫ eV_left ≪≫ hVW.isoSpec.symm
  refine ⟨VW, hwVW, VY, ⟨baseChangeMkIsoOfPullback f (etHom V ≫ hU.fromSpec) (VW.ι ≫ Wh) e_pb ?_⟩⟩
  have h1 : hVW.isoSpec.inv ≫ (VW.ι ≫ Wh) = p₀ ≫ hU₀.fromSpec := by
    dsimp only [p₀]
    rw [Category.assoc, Category.assoc, hU₀.isoSpec_hom_fromSpec,
      Scheme.Hom.resLE_comp_ι Wh hVW_sub]
  have h2 : eV_left.hom ≫ p₀ = etHom ((Spec.map (f.app U)).smallEtaleBaseChange.obj V) := by
    dsimp only [eV_left, Iso.trans_hom]
    rw [Category.assoc, etObjMkIso_hom_comp]
    exact etale_hom_w eV.hom
  dsimp only [e_pb, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, h1, ← Category.assoc eV_left.hom, h2,
    hpb_tot.isoPullback_inv_snd]

/-- **Affine universal homeomorphisms: lifting affine étale schemes suffices.** -/
theorem essSurj_smallEtaleBaseChange_Spec_of_affine {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [IsUniversalHomeomorphism (Spec.map φ)]
    (haff : ∀ (B : CommRingCat.{u}) (p₀ : Spec B ⟶ Spec S) (_ : Etale p₀),
      ∃ V : (Spec R).Etale,
        Nonempty ((Spec.map φ).smallEtaleBaseChange.obj V ≅ Etale.mk p₀)) :
    (Spec.map φ).smallEtaleBaseChange.EssSurj := by
  refine essSurj_smallEtaleBaseChange_of_local_lifts (Spec.map φ) fun WL Wh _ w ↦ ?_
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := ⊤) trivial
  let p₀ : Spec Γ(WL, U) ⟶ Spec S := hU.isoSpec.inv ≫ U.ι ≫ Wh
  have : Etale hU.isoSpec.inv := inferInstance
  have hp₀_et : Etale p₀ := inferInstance
  obtain ⟨V, ⟨eV⟩⟩ := haff Γ(WL, U) p₀ hp₀_et
  refine ⟨U, hwU, V, ⟨eV ≪≫ etaleIsoMkTarget (U.ι ≫ Wh)
    (etObjMkIso p₀ ≪≫ hU.isoSpec.symm) ?_⟩⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact etObjMkIso_hom_comp p₀

/-- **Global reduction to affine universal homeomorphisms.**
If `(Spec.map φ).smallEtaleBaseChange.EssSurj` holds for every affine universal homeomorphism,
then `f.smallEtaleBaseChange.EssSurj` holds for every universal homeomorphism `f : X ⟶ Y`. -/
theorem essSurj_smallEtaleBaseChange_of_forall_Spec
    (hSpec : ∀ (R S : CommRingCat.{u}) (φ : R ⟶ S) [IsUniversalHomeomorphism (Spec.map φ)],
      (Spec.map φ).smallEtaleBaseChange.EssSurj)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsUniversalHomeomorphism f] :
    f.smallEtaleBaseChange.EssSurj := by
  refine essSurj_smallEtaleBaseChange_of_affine_lifts f fun U hU B p₀ _ ↦ ?_
  have hU₀ : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have hsq_nat : (f ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (f.app U) = (f ∣_ U) ≫ U.toSpecΓ :=
    Scheme.Opens.toSpecΓ_naturality f U
  have hpb_fromSpec : IsPullback (Spec.map (f.app U)) hU₀.fromSpec hU.fromSpec f :=
    IsPullback.of_iso (isPullback_morphismRestrict f U) hU₀.isoSpec hU.isoSpec
      (Iso.refl X) (Iso.refl Y) hsq_nat.symm
      ((Category.comp_id _).trans hU₀.isoSpec_hom_fromSpec.symm)
      ((Category.comp_id _).trans hU.isoSpec_hom_fromSpec.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsUniversalHomeomorphism (Spec.map (f.app U)) :=
    MorphismProperty.of_isPullback hpb_fromSpec.flip inferInstance
  have := hSpec Γ(Y, U) Γ(X, f ⁻¹ᵁ U) (f.app U)
  exact ⟨(Spec.map (f.app U)).smallEtaleBaseChange.objPreimage (Etale.mk p₀),
    ⟨(Spec.map (f.app U)).smallEtaleBaseChange.objObjPreimageIso (Etale.mk p₀)⟩⟩

/-- **Topological invariance for thickenings**: along any thickening `i : X₀ ⟶ X`,
`i.smallEtaleBaseChange` is essentially surjective. -/
theorem essSurj_smallEtaleBaseChange_of_isThickening {X₀ X : Scheme.{u}} (i : X₀ ⟶ X)
    [IsThickening i] : i.smallEtaleBaseChange.EssSurj := by
  refine essSurj_smallEtaleBaseChange_of_affine_lifts i fun U hU B p₀ _ ↦ ?_
  obtain ⟨A, p, het_p, e_lift, he_snd⟩ :=
    Scheme.exists_etale_Spec_lift_of_surjective (i.app U) (i.app_surjective U hU) p₀
  let _ := het_p
  exact ⟨Etale.mk p, ⟨baseChangeMkIsoOfPullback (Spec.map (i.app U)) p p₀ e_lift.symm
    ((Iso.inv_comp_eq e_lift).mpr he_snd.symm)⟩⟩

end AffineAndThickening

/-! ### 4. Two-out-of-Three and Reduction to Reduced Injective Affine Maps -/

section TwoOutOfThree

/-- Base change along an isomorphism of schemes is essentially surjective. -/
theorem essSurj_smallEtaleBaseChange_of_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    f.smallEtaleBaseChange.EssSurj :=
  essSurj_smallEtaleBaseChange_of_isThickening f

/-- Composition preserves essential surjectivity of `smallEtaleBaseChange`. -/
theorem essSurj_smallEtaleBaseChange_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.smallEtaleBaseChange.EssSurj] [g.smallEtaleBaseChange.EssSurj] :
    (f ≫ g).smallEtaleBaseChange.EssSurj :=
  Functor.essSurj_of_iso (smallEtaleBaseChangeComp f g).symm

/-- If `(f ≫ g).smallEtaleBaseChange` is essentially surjective, then so is
`f.smallEtaleBaseChange`. -/
theorem essSurj_smallEtaleBaseChange_of_comp_left {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [(f ≫ g).smallEtaleBaseChange.EssSurj] :
    f.smallEtaleBaseChange.EssSurj := by
  refine ⟨fun W ↦ ?_⟩
  let V := (f ≫ g).smallEtaleBaseChange.objPreimage W
  let e : (f ≫ g).smallEtaleBaseChange.obj V ≅ W :=
    (f ≫ g).smallEtaleBaseChange.objObjPreimageIso W
  exact ⟨g.smallEtaleBaseChange.obj V, ⟨((smallEtaleBaseChangeComp f g).app V).symm ≪≫ e⟩⟩

/-- If `f` is a universal homeomorphism and `(f ≫ g).smallEtaleBaseChange` is essentially
surjective, then so is `g.smallEtaleBaseChange`. -/
theorem essSurj_smallEtaleBaseChange_of_comp_right {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsUniversalHomeomorphism f] [(f ≫ g).smallEtaleBaseChange.EssSurj] :
    g.smallEtaleBaseChange.EssSurj := by
  refine ⟨fun W ↦ ?_⟩
  let V := (f ≫ g).smallEtaleBaseChange.objPreimage (f.smallEtaleBaseChange.obj W)
  let e : (f ≫ g).smallEtaleBaseChange.obj V ≅ f.smallEtaleBaseChange.obj W :=
    (f ≫ g).smallEtaleBaseChange.objObjPreimageIso (f.smallEtaleBaseChange.obj W)
  let e' : f.smallEtaleBaseChange.obj (g.smallEtaleBaseChange.obj V) ≅
      f.smallEtaleBaseChange.obj W :=
    ((smallEtaleBaseChangeComp f g).app V).symm ≪≫ e
  exact ⟨V, ⟨f.smallEtaleBaseChange.preimageIso e'⟩⟩

/-- Any ring homomorphism maps nilpotent elements to nilpotent elements. -/
lemma nilradical_le_comap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    _root_.nilradical R ≤ Ideal.comap φ (_root_.nilradical S) := by
  rintro x ⟨n, hn⟩
  exact ⟨n, by rw [← map_pow, Ideal.mem_bot.mp hn, map_zero]; exact Ideal.zero_mem _⟩

/-- The induced ring homomorphism `R ⧸ nilradical R ⟶ S ⧸ nilradical S` between reduced quotients
of an affine universal homeomorphism is injective and induces a universal homeomorphism on
`Spec`. -/
theorem isUniversalHomeomorphism_Spec_quotient_nilradical {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [IsUniversalHomeomorphism (Spec.map φ)] :
    let φ_red : CommRingCat.of (R ⧸ _root_.nilradical R) ⟶
        CommRingCat.of (S ⧸ _root_.nilradical S) :=
      CommRingCat.ofHom (Ideal.quotientMap (_root_.nilradical S) φ.hom (nilradical_le_comap φ.hom))
    IsUniversalHomeomorphism (Spec.map φ_red) ∧ Function.Injective φ_red := by
  intro φ_red
  let qR : R ⟶ CommRingCat.of (R ⧸ _root_.nilradical R) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (_root_.nilradical R))
  let qS : S ⟶ CommRingCat.of (S ⧸ _root_.nilradical S) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (_root_.nilradical S))
  have hsq : qR ≫ φ_red = φ ≫ qS := by
    ext r; rfl
  have hqS_thick : IsThickening (Spec.map qS) :=
    (IsThickening.SpecMap_iff qS Ideal.Quotient.mk_surjective).mpr (by
      change RingHom.ker (Ideal.Quotient.mk (_root_.nilradical S)) ≤ _root_.nilradical S
      rw [Ideal.mk_ker])
  have hφ_uh := (IsUniversalHomeomorphism.SpecMap_iff φ).mp inferInstance
  have hint_red : φ_red.hom.IsIntegral := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp_monic, hp_eval⟩ := hφ_uh.1 s
    refine ⟨p.map qR.hom, hp_monic.map qR.hom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : φ_red.hom.comp qR.hom = qS.hom.comp φ.hom :=
      congrArg CommRingCat.Hom.hom hsq
    rw [hcomp]
    change Polynomial.eval₂ (qS.hom.comp φ.hom) (qS.hom s) p = 0
    rw [← Polynomial.hom_eval₂, hp_eval, map_zero]
  have hsurj_red : Function.Surjective (PrimeSpectrum.comap φ_red.hom) := by
    intro p
    obtain ⟨q, hq⟩ := hφ_uh.2.2 (PrimeSpectrum.comap qR.hom p)
    obtain ⟨q', hq'⟩ : ∃ q' : PrimeSpectrum (S ⧸ _root_.nilradical S),
        PrimeSpectrum.comap qS.hom q' = q := by
      have : Surjective (Spec.map qS) := inferInstance
      obtain ⟨q', hq'⟩ := (Spec.map qS).surjective q
      exact ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    have hqR_inj : Function.Injective (PrimeSpectrum.comap qR.hom) :=
      PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    apply hqR_inj
    have hcomp_eq : PrimeSpectrum.comap qR.hom (PrimeSpectrum.comap φ_red.hom q') =
        PrimeSpectrum.comap φ.hom (PrimeSpectrum.comap qS.hom q') := by
      rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
      exact congrArg (fun f : R →+* (S ⧸ _root_.nilradical S) ↦ PrimeSpectrum.comap f q')
        (congrArg CommRingCat.Hom.hom hsq)
    rw [hcomp_eq, hq', hq]
  have hinj_field : ∀ (K : Type u) [Field K],
      Function.Injective (fun g : CommRingCat.of (S ⧸ _root_.nilradical S) ⟶ CommRingCat.of K ↦
        φ_red ≫ g) := by
    intro K _ g₁ g₂ hg
    dsimp only at hg
    have hg' : φ ≫ (qS ≫ g₁) = φ ≫ (qS ≫ g₂) := by
      rw [← Category.assoc, ← hsq, Category.assoc, hg, ← Category.assoc, hsq, Category.assoc]
    have hqS_eq : qS ≫ g₁ = qS ≫ g₂ := hφ_uh.2.1 K hg'
    apply CommRingCat.hom_ext
    ext s
    exact ConcreteCategory.congr_hom hqS_eq s
  have huh_red : IsUniversalHomeomorphism (Spec.map φ_red) :=
    (IsUniversalHomeomorphism.SpecMap_iff φ_red).mpr ⟨hint_red, hinj_field, hsurj_red⟩
  refine ⟨huh_red, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hred : _root_.IsReduced (R ⧸ _root_.nilradical R) :=
    (Ideal.isRadical_iff_quotient_reduced (_root_.nilradical R)).mp (Ideal.radical_isRadical ⊥)
  have hnil : r ∈ _root_.nilradical (R ⧸ _root_.nilradical R) := by
    rw [_root_.nilradical_eq_sInf (R ⧸ _root_.nilradical R)]
    simp only [Ideal.mem_sInf, Set.mem_ofPred_eq]
    intro P hP
    obtain ⟨Q, hQ⟩ := hsurj_red ⟨P, hP⟩
    have : r ∈ (PrimeSpectrum.comap φ_red.hom Q).asIdeal := by
      change φ_red r ∈ Q.asIdeal
      rw [hr]
      exact Q.asIdeal.zero_mem
    simpa [hQ] using this
  exact hred.eq_zero r hnil

/-- **Nilradical reduction**: for an affine universal homeomorphism `Spec.map φ`, essential
surjectivity follows from essential surjectivity of its reduced quotient
`R ⧸ nilradical R ⟶ S ⧸ nilradical S`. -/
theorem essSurj_smallEtaleBaseChange_Spec_of_quotient_nilradical {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hred : (Spec.map (CommRingCat.ofHom
      (Ideal.quotientMap (_root_.nilradical S) φ.hom
        (nilradical_le_comap φ.hom)))).smallEtaleBaseChange.EssSurj) :
    (Spec.map φ).smallEtaleBaseChange.EssSurj := by
  let qR : R ⟶ CommRingCat.of (R ⧸ _root_.nilradical R) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (_root_.nilradical R))
  let qS : S ⟶ CommRingCat.of (S ⧸ _root_.nilradical S) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (_root_.nilradical S))
  let φ_red : CommRingCat.of (R ⧸ _root_.nilradical R) ⟶
      CommRingCat.of (S ⧸ _root_.nilradical S) :=
    CommRingCat.ofHom (Ideal.quotientMap (_root_.nilradical S) φ.hom (nilradical_le_comap φ.hom))
  have hqR_thick : IsThickening (Spec.map qR) :=
    (IsThickening.SpecMap_iff qR Ideal.Quotient.mk_surjective).mpr (by
      change RingHom.ker (Ideal.Quotient.mk (_root_.nilradical R)) ≤ _root_.nilradical R
      rw [Ideal.mk_ker])
  have hqS_thick : IsThickening (Spec.map qS) :=
    (IsThickening.SpecMap_iff qS Ideal.Quotient.mk_surjective).mpr (by
      change RingHom.ker (Ideal.Quotient.mk (_root_.nilradical S)) ≤ _root_.nilradical S
      rw [Ideal.mk_ker])
  have : (Spec.map qR).smallEtaleBaseChange.EssSurj :=
    essSurj_smallEtaleBaseChange_of_isThickening (Spec.map qR)
  have : (Spec.map φ_red).smallEtaleBaseChange.EssSurj := hred
  have : (Spec.map φ_red ≫ Spec.map qR).smallEtaleBaseChange.EssSurj :=
    essSurj_smallEtaleBaseChange_comp (Spec.map φ_red) (Spec.map qR)
  have hspec_sq : Spec.map φ_red ≫ Spec.map qR = Spec.map qS ≫ Spec.map φ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have : (Spec.map qS ≫ Spec.map φ).smallEtaleBaseChange.EssSurj := hspec_sq ▸ inferInstance
  exact essSurj_smallEtaleBaseChange_of_comp_right (Spec.map qS) (Spec.map φ)

end TwoOutOfThree

end AlgebraicGeometry.Scheme.Hom
