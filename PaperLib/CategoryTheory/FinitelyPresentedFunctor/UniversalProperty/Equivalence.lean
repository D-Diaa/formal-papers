module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Extension

import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Universal Equivalence for Cokernel-Preserving Additive Functors on `mod C`

For a preadditive category `C` with binary biproducts and a preadditive category `D` with
cokernels, this module proves that every cokernel extension `TauCeti.modExtend Φ : mod C ⥤ D`
preserves all cokernels, coequalizers, and (when `C` is nonempty and `D` has a zero object) finite
colimits, and establishes the universal equivalence
`CokernelPreservingAdditiveFunctor (mod C) D ≌ (C ⥤+ D)` witnessing `mod C` as the free cokernel
completion of `C`.

## Main declarations

- `CategoryTheory.cokernelPreservingAdditiveFunctor`,
  `CategoryTheory.cokernelPreservingAdditiveFunctor_def`,
  `CategoryTheory.cokernelPreservingAdditiveFunctor_iff`,
  `CategoryTheory.CokernelPreservingAdditiveFunctor`,
  `CategoryTheory.cokernelPreservingAdditiveFunctor_eq_inf_preservesColimitsOfShape`,
  `CategoryTheory.CokernelPreservingAdditiveFunctor.of`: object property and full subcategory of
  cokernel-preserving additive functors.
- `TauCeti.modYonedaRestrictionFunctor`, `TauCeti.modYonedaRestrictionFunctor_def`,
  `TauCeti.modYonedaRestrictionFunctor_obj_obj`, `TauCeti.modYonedaRestrictionFunctor_map_hom`:
  restriction functor `CokernelPreservingAdditiveFunctor (mod C) D ⥤ (C ⥤+ D)` along `modYoneda`.
- `TauCeti.preservesColimit_parallelPair_zero_modExtend`,
  `TauCeti.preservesColimitsOfShape_walkingParallelPair_modExtend`,
  `TauCeti.preservesFiniteColimits_modExtend`: cokernel, coequalizer, and finite-colimit
  preservation of `modExtend Φ` when `[HasBinaryBiproducts C]`.
- `TauCeti.modExtendFunctor`, `TauCeti.modExtendEquivalence`: the cokernel extension functor
  `(C ⥤+ D) ⥤ CokernelPreservingAdditiveFunctor (mod C) D` and the universal equivalence
  `CokernelPreservingAdditiveFunctor (mod C) D ≌ (C ⥤+ D)`.
-/

public section

universe v v' u u'

open CategoryTheory Limits

namespace CategoryTheory

section CokernelPreservingAdditiveFunctor

variable (C : Type u) [Category.{v} C] [Preadditive C]
variable (D : Type u') [Category.{v'} D] [Preadditive D]

/-- The object property on `C ⥤ D` spanned by additive functors that preserve all cokernels. -/
@[expose] def cokernelPreservingAdditiveFunctor : ObjectProperty (C ⥤ D) :=
  fun F ↦ F.Additive ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F

variable {C D} in
/-- Defining equation for `cokernelPreservingAdditiveFunctor C D`. -/
theorem cokernelPreservingAdditiveFunctor_def (F : C ⥤ D) :
    cokernelPreservingAdditiveFunctor C D F =
      (F.Additive ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F) := rfl

variable {C D} in
/-- Characterization of membership in `cokernelPreservingAdditiveFunctor C D`. -/
@[grind =]
lemma cokernelPreservingAdditiveFunctor_iff (F : C ⥤ D) :
    cokernelPreservingAdditiveFunctor C D F ↔
      F.Additive ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F := Iff.rfl

/-- Full subcategory of `C ⥤ D` spanned by additive functors preserving cokernels. -/
abbrev CokernelPreservingAdditiveFunctor :=
  (cokernelPreservingAdditiveFunctor C D).FullSubcategory

variable {C D} in
/-- Underlying additivity of a bundled cokernel-preserving additive functor. -/
instance instAdditiveCokernelPreservingAdditiveFunctorObj
    (F : CokernelPreservingAdditiveFunctor C D) : F.obj.Additive := F.property.1

variable {C D} in
/-- Cokernel preservation for a bundled cokernel-preserving additive functor. -/
instance instPreservesColimitParallelPairZeroCokernelPreservingAdditiveFunctorObj
    (F : CokernelPreservingAdditiveFunctor C D) {X Y : C} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) F.obj := F.property.2 f

/-- Closure of `cokernelPreservingAdditiveFunctor C D` under natural isomorphisms. -/
instance instIsClosedUnderIsomorphismsCokernelPreservingAdditiveFunctor :
    (cokernelPreservingAdditiveFunctor C D).IsClosedUnderIsomorphisms where
  of_iso e hF := by
    have : _ := hF.1
    refine ⟨Functor.additive_of_iso e, fun X Y f ↦ ?_⟩
    have := hF.2 f
    exact preservesColimit_of_natIso _ e

/-- When `C` has binary biproducts, an additive functor `C ⥤ D` preserves cokernels if and only if
it preserves all coequalizers (`PreservesColimitsOfShape WalkingParallelPair`). -/
theorem cokernelPreservingAdditiveFunctor_eq_inf_preservesColimitsOfShape
    [HasBinaryBiproducts C] :
    cokernelPreservingAdditiveFunctor C D =
      additiveFunctor C D ⊓ ObjectProperty.preservesColimitsOfShape WalkingParallelPair := by
  ext F
  refine ⟨fun ⟨hAdd, hCok⟩ ↦ ⟨hAdd, ?_⟩, fun ⟨hAdd, _⟩ ↦ ⟨hAdd, fun _ _ _ ↦ inferInstance⟩⟩
  have : F.Additive := hAdd
  have := hCok
  exact Functor.preservesCoequalizers_of_preservesCokernels F

variable {C D} in
/-- Construct a bundled cokernel-preserving additive functor from an additive functor preserving
all cokernels. -/
@[expose] def CokernelPreservingAdditiveFunctor.of (F : C ⥤ D) [F.Additive]
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F] :
    CokernelPreservingAdditiveFunctor C D :=
  ⟨F, ⟨inferInstance, fun _ _ _ ↦ inferInstance⟩⟩

variable {C D} in
/-- Defining equation for `CokernelPreservingAdditiveFunctor.of`. -/
theorem CokernelPreservingAdditiveFunctor.of_def (F : C ⥤ D) [F.Additive]
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F] :
    CokernelPreservingAdditiveFunctor.of F = ⟨F, ⟨inferInstance, fun _ _ _ ↦ inferInstance⟩⟩ := rfl

variable {C D} in
/-- The underlying functor of `CokernelPreservingAdditiveFunctor.of F` is `F`. -/
@[simp]
lemma CokernelPreservingAdditiveFunctor.of_obj (F : C ⥤ D) [F.Additive]
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F] :
    (CokernelPreservingAdditiveFunctor.of F).obj = F := rfl

end CokernelPreservingAdditiveFunctor

end CategoryTheory

namespace TauCeti

section Restriction

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

variable (C D) in
/-- Restriction functor `CokernelPreservingAdditiveFunctor (mod C) D ⥤ (C ⥤+ D)` given by
precomposition with `modYoneda : C ⥤ mod C`. -/
@[expose] def modYonedaRestrictionFunctor :
    CokernelPreservingAdditiveFunctor (isFinitelyPresentedFunctor C).FullSubcategory D ⥤
      (C ⥤+ D) where
  obj Ψ := AdditiveFunctor.of (modYoneda ⋙ Ψ.obj)
  map α := ObjectProperty.homMk (Functor.whiskerLeft modYoneda α.hom)

/-- Defining equation for `modYonedaRestrictionFunctor C D`. -/
theorem modYonedaRestrictionFunctor_def :
    modYonedaRestrictionFunctor C D =
      { obj := fun Ψ ↦ AdditiveFunctor.of (modYoneda ⋙ Ψ.obj)
        map := fun α ↦ ObjectProperty.homMk (Functor.whiskerLeft modYoneda α.hom) } := rfl

/-- The underlying functor of `(modYonedaRestrictionFunctor C D).obj Ψ` is `modYoneda ⋙ Ψ.obj`. -/
@[simp]
lemma modYonedaRestrictionFunctor_obj_obj
    (Ψ : CokernelPreservingAdditiveFunctor (isFinitelyPresentedFunctor C).FullSubcategory D) :
    ((modYonedaRestrictionFunctor C D).obj Ψ).obj = modYoneda ⋙ Ψ.obj := rfl

/-- The underlying natural transformation of `(modYonedaRestrictionFunctor C D).map α` is
`Functor.whiskerLeft modYoneda α.hom`. -/
@[simp]
lemma modYonedaRestrictionFunctor_map_hom
    {Ψ Ψ' : CokernelPreservingAdditiveFunctor (isFinitelyPresentedFunctor C).FullSubcategory D}
    (α : Ψ ⟶ Ψ') :
    ((modYonedaRestrictionFunctor C D).map α).hom = Functor.whiskerLeft modYoneda α.hom := rfl

/-- Additivity of the restriction functor `modYonedaRestrictionFunctor C D`. -/
instance instAdditiveModYonedaRestrictionFunctor :
    (modYonedaRestrictionFunctor C D).Additive where map_add := rfl

end Restriction

section CokernelPreservationAndUniversalEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCokernels D]

/-- When `C` has binary biproducts, `modExtend Φ` preserves the cokernel of every morphism
`φ : F ⟶ G` in `mod C`. -/
instance preservesColimit_parallelPair_zero_modExtend (Φ : C ⥤ D) [Φ.Additive]
    {F G : (isFinitelyPresentedFunctor C).FullSubcategory} (φ : F ⟶ G) :
    PreservesColimit (parallelPair φ 0) (modExtend Φ) := by
  let c : CokernelCofork φ := CokernelCofork.ofπ (cokernel.π φ) (cokernel.condition φ)
  let hc : IsColimit c :=
    IsColimit.ofIsoColimit (cokernelIsCokernel φ) (Cofork.ext (Iso.refl _) (by simp [c]))
  obtain ⟨XF, YF, fF, pF, wF, ⟨hcF⟩⟩ := isFinitelyPresentedFunctor_iff_exists_isColimit.1 F.property
  obtain ⟨XG, YG, fG, pG, wG, ⟨hcG⟩⟩ := isFinitelyPresentedFunctor_iff_exists_isColimit.1 G.property
  refine preservesColimit_of_preserves_colimit_cocone hc ?_
  have := (isFinitelyPresentedFunctor C).preservesCokernels_ι φ
  let hcι := CokernelCofork.mapIsColimit c hc (isFinitelyPresentedFunctor C).ι
  have : Epi c.π.hom := Cofork.IsColimit.epi hcι
  have : Epi pF := Cofork.IsColimit.epi hcF
  have : Epi pG := Cofork.IsColimit.epi hcG
  let hcF_mod := isColimitModYonedaCokernelCofork (F := F) hcF
  let hcG_mod := isColimitModYonedaCokernelCofork (F := G) hcG
  let hlift := exists_preadditiveYoneda_map_comp_eq pG (pF ≫ φ.hom)
  let β := hlift.choose
  have hβ : preadditiveYoneda.map β ≫ pG = pF ≫ φ.hom := hlift.choose_spec
  let hgb : XG ⊞ YF ⟶ YG := biprod.desc fG β
  have hwH : preadditiveYoneda.map hgb ≫ (pG ≫ c.π.hom) = 0 := by
    have hφπ : φ.hom ≫ c.π.hom = 0 := congrArg InducedCategory.Hom.hom (cokernel.condition φ)
    simp [hgb, biprod.desc_eq, reassoc_of% wG, reassoc_of% hβ, hφπ]
  let hcH_ab : IsColimit (CokernelCofork.ofπ (pG ≫ c.π.hom) hwH) := by
    have hg : preadditiveYoneda.map fG =
        preadditiveYoneda.map biprod.inl ≫ preadditiveYoneda.map hgb := by
      rw [← Functor.map_comp, biprod.inl_desc]
    have hu : preadditiveYoneda.map β =
        preadditiveYoneda.map biprod.inr ≫ preadditiveYoneda.map hgb := by
      rw [← Functor.map_comp, biprod.inr_desc]
    refine CokernelCofork.IsColimit.ofπ' _ _ fun t ht ↦ ?_
    obtain ⟨t', ht'⟩ := CokernelCofork.IsColimit.desc' hcG t
      (by rw [hg, Category.assoc, ht, comp_zero])
    rw [Cofork.π_ofπ] at ht'
    obtain ⟨t'', ht''⟩ := CokernelCofork.IsColimit.desc' hcι t' (by
      rw [← cancel_epi pF]
      have hφt' : (pF ≫ φ.hom) ≫ t' = 0 := by
        rw [← hβ, Category.assoc, ht', hu, Category.assoc, ht, comp_zero]
      simpa using hφt')
    exact ⟨t'', by rw [Category.assoc]; exact (congrArg (pG ≫ ·) ht'').trans ht'⟩
  let hcH := isColimitModYonedaCokernelCofork (F := c.pt) hcH_ab
  apply (CokernelCofork.isColimitMapCoconeEquiv c (modExtend Φ)).2
  let eF := modExtendPresentationIso Φ hcF_mod
  let eG := modExtendPresentationIso Φ hcG_mod
  let eH := modExtendPresentationIso Φ hcH
  have hcommG : (cokernel.π (Φ.map fG) ≫ eG.inv) ≫ (modExtend Φ).map c.π =
      cokernel.π (Φ.map hgb) ≫ eH.inv := by
    dsimp only [eG, eH]
    rw [cokernel_π_modExtendPresentationIso_inv, cokernel_π_modExtendPresentationIso_inv,
      Category.assoc, ← (modExtend Φ).map_comp]
    rfl
  have hcommF := cokernel_π_modExtendPresentationIso_inv_map_hom Φ hcF_mod hcG_mod
    (ObjectProperty.hom_ext _ hβ)
  have : Epi ((modExtend Φ).map c.π) := by
    have : Epi ((cokernel.π (Φ.map fG) ≫ eG.inv) ≫ (modExtend Φ).map c.π) :=
      hcommG.symm ▸ (epi_comp (cokernel.π (Φ.map hgb)) eH.inv)
    exact epi_of_epi (cokernel.π (Φ.map fG) ≫ eG.inv) ((modExtend Φ).map c.π)
  have : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBiproducts Φ
  refine CokernelCofork.IsColimit.ofπ' _
    (by rw [← (modExtend Φ).map_comp, CokernelCofork.condition, (modExtend Φ).map_zero])
    fun t ht ↦ ?_
  have htG : Φ.map fG ≫ (cokernel.π (Φ.map fG) ≫ eG.inv ≫ t) = 0 := by
    rw [← Category.assoc, cokernel.condition, zero_comp]
  have htβ : Φ.map β ≫ (cokernel.π (Φ.map fG) ≫ eG.inv ≫ t) = 0 := by
    have := (hcommF =≫ (eG.inv ≫ t)).symm
    simpa [eF, eG, Category.assoc, ht] using this
  have hthgb : Φ.map hgb ≫ (cokernel.π (Φ.map fG) ≫ eG.inv ≫ t) = 0 := by
    rw [← cancel_epi (Φ.mapBiprod XG YF).inv]
    apply biprod.hom_ext'
    · rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc, ← Φ.map_comp_assoc, biprod.inl_desc, htG,
        comp_zero, comp_zero]
    · rw [Functor.mapBiprod_inv, biprod.inr_desc_assoc, ← Φ.map_comp_assoc, biprod.inr_desc, htβ,
        comp_zero, comp_zero]
  let d := cokernel.desc (Φ.map hgb) (cokernel.π (Φ.map fG) ≫ eG.inv ≫ t) hthgb
  refine ⟨eH.hom ≫ d, ?_⟩
  rw [← cancel_epi eG.inv, ← cancel_epi (cokernel.π (Φ.map fG)),
    reassoc_of% hcommG, Iso.inv_hom_id_assoc]
  exact cokernel.π_desc _ _ _

/-- When `C` has binary biproducts, `modExtend Φ` preserves all coequalizers. -/
instance preservesColimitsOfShape_walkingParallelPair_modExtend (Φ : C ⥤ D) [Φ.Additive] :
    PreservesColimitsOfShape WalkingParallelPair (modExtend Φ) := by
  have : HasBinaryBiproducts (isFinitelyPresentedFunctor C).FullSubcategory :=
    .of_hasBinaryProducts
  exact Functor.preservesCoequalizers_of_preservesCokernels (modExtend Φ)

/-- When `C` is nonempty with binary biproducts and `D` has a zero object, `modExtend Φ` preserves
all finite colimits. -/
instance preservesFiniteColimits_modExtend [Nonempty C] [HasZeroObject D]
    (Φ : C ⥤ D) [Φ.Additive] : PreservesFiniteColimits (modExtend Φ) := by
  have : HasBinaryBiproducts (isFinitelyPresentedFunctor C).FullSubcategory :=
    .of_hasBinaryProducts
  have : HasCoequalizers (isFinitelyPresentedFunctor C).FullSubcategory :=
    Preadditive.hasCoequalizers_of_hasCokernels
  exact Functor.preservesFiniteColimits_of_preservesCokernels (modExtend Φ)

variable (C D) in
/-- Cokernel extension functor `(C ⥤+ D) ⥤ CokernelPreservingAdditiveFunctor (mod C) D` sending
each additive functor `Φ : C ⥤+ D` to `modExtend Φ.obj`. -/
@[expose] noncomputable def modExtendFunctor :
    (C ⥤+ D) ⥤
      CokernelPreservingAdditiveFunctor (isFinitelyPresentedFunctor C).FullSubcategory D where
  obj Φ := CokernelPreservingAdditiveFunctor.of (modExtend Φ.obj)
  map τ := ObjectProperty.homMk (modExtendNatTrans τ.hom)
  map_id Φ := ObjectProperty.hom_ext _ (modExtendNatTrans_id Φ.obj)
  map_comp τ₁ τ₂ := ObjectProperty.hom_ext _ (modExtendNatTrans_comp τ₁.hom τ₂.hom)

/-- Defining equation for `modExtendFunctor C D`. -/
theorem modExtendFunctor_def :
    modExtendFunctor C D =
      { obj := fun Φ ↦ CokernelPreservingAdditiveFunctor.of (modExtend Φ.obj)
        map := fun τ ↦ ObjectProperty.homMk (modExtendNatTrans τ.hom)
        map_id := fun Φ ↦ ObjectProperty.hom_ext _ (modExtendNatTrans_id Φ.obj)
        map_comp := fun τ₁ τ₂ ↦ ObjectProperty.hom_ext _ (modExtendNatTrans_comp τ₁.hom τ₂.hom) } :=
  rfl

/-- The underlying functor of `(modExtendFunctor C D).obj Φ` is `modExtend Φ.obj`. -/
@[simp]
lemma modExtendFunctor_obj_obj (Φ : C ⥤+ D) :
    ((modExtendFunctor C D).obj Φ).obj = modExtend Φ.obj := rfl

/-- The underlying natural transformation of `(modExtendFunctor C D).map τ` is
`modExtendNatTrans τ.hom`. -/
@[simp]
lemma modExtendFunctor_map_hom {Φ Φ' : C ⥤+ D} (τ : Φ ⟶ Φ') :
    ((modExtendFunctor C D).map τ).hom = modExtendNatTrans τ.hom := rfl

/-- Additivity of the cokernel extension functor `modExtendFunctor C D`. -/
instance instAdditiveModExtendFunctor : (modExtendFunctor C D).Additive where
  map_add {_ _ τ₁ τ₂} := ObjectProperty.hom_ext _ (modExtendNatTrans_add τ₁.hom τ₂.hom)

variable (C D) in
/-- **Universal property of `mod C` as free cokernel completion.** When `C` has binary biproducts
and `D` has cokernels, restriction along `modYoneda : C ⥤ mod C` defines an equivalence of
categories between cokernel-preserving additive functors `mod C ⥤ D` and additive functors
`C ⥤+ D`, with quasi-inverse `modExtendFunctor C D`. -/
@[expose] noncomputable def modExtendEquivalence :
    CokernelPreservingAdditiveFunctor (isFinitelyPresentedFunctor C).FullSubcategory D ≌
      (C ⥤+ D) where
  functor := modYonedaRestrictionFunctor C D
  inverse := modExtendFunctor C D
  unitIso := NatIso.ofComponents
    (fun Ψ ↦ ObjectProperty.isoMk _ (modExtendCompModYonedaIso Ψ.obj).symm)
    (fun {Ψ Ψ'} α ↦ ObjectProperty.hom_ext _ (by
      apply (modExtend_natTrans_ext (fun _ _ _ ↦ inferInstance)).2
      change Functor.whiskerLeft modYoneda
          (α.hom ≫ (modExtendCompModYonedaIso Ψ'.obj).inv) =
        Functor.whiskerLeft modYoneda
          ((modExtendCompModYonedaIso Ψ.obj).inv ≫
            modExtendNatTrans (Functor.whiskerLeft modYoneda α.hom))
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp,
        whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv,
        whiskerLeft_modYoneda_modExtendNatTrans,
        whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv,
        Iso.inv_hom_id_assoc]))
  counitIso := NatIso.ofComponents
    (fun Φ ↦ ObjectProperty.isoMk _ (modYonedaCompModExtendIso Φ.obj))
    (fun {Φ Φ'} τ ↦ ObjectProperty.hom_ext _ (by
      ext Y; exact modExtendNatTrans_app_modYoneda_comp_hom τ.hom Y))
  functor_unitIso_comp Ψ := ObjectProperty.hom_ext _ (by
    change Functor.whiskerLeft modYoneda (modExtendCompModYonedaIso Ψ.obj).inv ≫
        (modYonedaCompModExtendIso (modYoneda ⋙ Ψ.obj)).hom = 𝟙 (modYoneda ⋙ Ψ.obj)
    rw [whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv, Iso.inv_hom_id])

/-- The forward functor of `modExtendEquivalence C D` is `modYonedaRestrictionFunctor C D`. -/
@[simp]
lemma modExtendEquivalence_functor :
    (modExtendEquivalence C D).functor = modYonedaRestrictionFunctor C D := rfl

/-- The quasi-inverse functor of `modExtendEquivalence C D` is `modExtendFunctor C D`. -/
@[simp]
lemma modExtendEquivalence_inverse :
    (modExtendEquivalence C D).inverse = modExtendFunctor C D := rfl

/-- Underlying natural transformation of the counit forward component of
`modExtendEquivalence C D`. -/
@[simp]
lemma modExtendEquivalence_counitIso_hom_app_hom (Φ : C ⥤+ D) :
    ((modExtendEquivalence C D).counitIso.hom.app Φ).hom =
      (modYonedaCompModExtendIso Φ.obj).hom := rfl

/-- Underlying natural transformation of the counit inverse component of
`modExtendEquivalence C D`. -/
@[simp]
lemma modExtendEquivalence_counitIso_inv_app_hom (Φ : C ⥤+ D) :
    ((modExtendEquivalence C D).counitIso.inv.app Φ).hom =
      (modYonedaCompModExtendIso Φ.obj).inv := rfl

/-- Underlying natural transformation of the unit forward component of
`modExtendEquivalence C D`. -/
@[simp]
lemma modExtendEquivalence_unitIso_hom_app_hom
    (Ψ : CokernelPreservingAdditiveFunctor (isFinitelyPresentedFunctor C).FullSubcategory D) :
    ((modExtendEquivalence C D).unitIso.hom.app Ψ).hom =
      (modExtendCompModYonedaIso Ψ.obj).inv := rfl

/-- Underlying natural transformation of the unit inverse component of
`modExtendEquivalence C D`. -/
@[simp]
lemma modExtendEquivalence_unitIso_inv_app_hom
    (Ψ : CokernelPreservingAdditiveFunctor (isFinitelyPresentedFunctor C).FullSubcategory D) :
    ((modExtendEquivalence C D).unitIso.inv.app Ψ).hom =
      (modExtendCompModYonedaIso Ψ.obj).hom := rfl

end CokernelPreservationAndUniversalEquivalence

end TauCeti
