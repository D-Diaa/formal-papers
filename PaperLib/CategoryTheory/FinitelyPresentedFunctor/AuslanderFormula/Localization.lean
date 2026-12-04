module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Equivalence
public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Exactness
public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Extension
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.WeakKernels

import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield

/-!
# Effaceable Functors and Auslander's Formula via Bousfield–Serre Localization

For an abelian category `C`, extending `𝟭 C` along
`TauCeti.modYoneda : C ⥤ (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory` produces an exact
cokernel reflection functor `TauCeti.modCokernelReflection C` left adjoint to `modYoneda`. Its
categorical kernel coincides with the Serre subcategory `TauCeti.isEffaceableMod C` of finitely
presented locally effaceable functors (`CategoryTheory.IsLocallyEffaceable`), yielding Auslander's
formula `(isEffaceableMod C).isoModSerre.Localization ≌ C`
(`TauCeti.auslanderFormulaEquivalence`).

## Main declarations

- `CategoryTheory.IsLocallyEffaceable`, `CategoryTheory.isLocallyEffaceable_iff`,
  `CategoryTheory.IsLocallyEffaceable.of_iso`, `CategoryTheory.isLocallyEffaceable_iff_of_iso`:
  locally effaceable additive presheaves `Cᵒᵖ ⥤ AddCommGrpCat`.
- `TauCeti.modCokernelReflection`, `TauCeti.modYonedaCompReflectionIso`,
  `TauCeti.modCokernelReflectionPresentationIso`,
  `TauCeti.isColimitModCokernelReflectionOfPresentation`,
  `TauCeti.modCokernelReflectionAdjunction`: the exact cokernel reflection `mod C ⥤ C`, its
  presentation colimit coforks, and the adjunction `modCokernelReflection C ⊣ modYoneda`.
- `TauCeti.isEffaceableMod`, `TauCeti.tfae_isEffaceableMod`,
  `TauCeti.isEffaceableMod_eq_kernel_modCokernelReflection`,
  `TauCeti.instIsSerreClassIsEffaceableMod`: the subcategory `eff C`, its five-way `List.TFAE`, and
  its `IsSerreClass` instance.
- `TauCeti.instIsLocalizationModCokernelReflection`, `TauCeti.isIso_modCokernelReflection_map_iff`,
  `TauCeti.instAbelianEffaceableLocalization`, `TauCeti.auslanderFormulaEquivalence`,
  `TauCeti.qCompAuslanderFormulaIso`: Bousfield–Serre localization of `mod C` by `eff C` and
  Auslander's formula `(mod C / eff C) ≌ C`.
-/

public section

universe v u

open CategoryTheory Limits Opposite ZeroObject

/-! ### Locally effaceable additive presheaves -/

namespace CategoryTheory

section LocallyEffaceable

variable {C : Type u} [Category.{v} C]

/-- A contravariant additive presheaf `F : Cᵒᵖ ⥤ AddCommGrpCat` is *locally effaceable* if every
local section `x : F.obj (op Z)` is annihilated along some epimorphism `e : W ⟶ Z` in `C`. -/
@[expose] def IsLocallyEffaceable (F : Cᵒᵖ ⥤ AddCommGrpCat.{v}) : Prop :=
  ∀ (Z : C) (x : F.obj (op Z)), ∃ (W : C) (e : W ⟶ Z), Epi e ∧ F.map e.op x = 0

/-- Defining equivalence for `CategoryTheory.IsLocallyEffaceable`. -/
@[grind =]
theorem isLocallyEffaceable_iff (F : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    IsLocallyEffaceable F ↔
      ∀ (Z : C) (x : F.obj (op Z)), ∃ (W : C) (e : W ⟶ Z), Epi e ∧ F.map e.op x = 0 := Iff.rfl

/-- Local effaceability of presheaves `Cᵒᵖ ⥤ AddCommGrpCat` is preserved under natural
isomorphisms. -/
theorem IsLocallyEffaceable.of_iso {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (i : F ≅ G)
    (hF : IsLocallyEffaceable F) : IsLocallyEffaceable G := by
  intro Z x
  obtain ⟨W, e, he, hx⟩ := hF Z (i.inv.app (op Z) x)
  have hnat : i.inv.app (op W) (G.map e.op x) = F.map e.op (i.inv.app (op Z) x) :=
    NatTrans.naturality_apply i.inv e.op x
  exact ⟨W, e, he, (AddCommGrpCat.mono_iff_injective (i.inv.app (op W))).1 inferInstance
    ((hnat.trans hx).trans (map_zero _).symm)⟩

/-- Isomorphic presheaves satisfy `IsLocallyEffaceable` simultaneously. -/
theorem isLocallyEffaceable_iff_of_iso {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (i : F ≅ G) :
    IsLocallyEffaceable F ↔ IsLocallyEffaceable G :=
  ⟨IsLocallyEffaceable.of_iso i, IsLocallyEffaceable.of_iso i.symm⟩

end LocallyEffaceable

end CategoryTheory

namespace TauCeti

/-! ### Cokernel reflection functor and reflection adjunction -/

section CokernelReflection

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (C) in
/-- The *cokernel reflection functor* `L : mod C ⥤ C` on finitely presented contravariant functors
over an abelian category `C`, defined as `modExtend (𝟭 C)` sending a functor presented by
`f : X ⟶ Y` to `cokernel f`. -/
@[expose] noncomputable def modCokernelReflection :
    (isFinitelyPresentedFunctor C).FullSubcategory ⥤ C := modExtend (𝟭 C)

/-- Defining equation for `TauCeti.modCokernelReflection`. -/
theorem modCokernelReflection_def : modCokernelReflection C = modExtend (𝟭 C) := rfl

/-- Additivity of `modCokernelReflection C`. -/
instance instAdditiveModCokernelReflection : (modCokernelReflection C).Additive :=
  inferInstanceAs (modExtend (𝟭 C)).Additive

/-- `modCokernelReflection C` preserves all finite colimits. -/
instance instPreservesFiniteColimitsModCokernelReflection :
    PreservesFiniteColimits (modCokernelReflection C) :=
  inferInstanceAs (PreservesFiniteColimits (modExtend (𝟭 C)))

/-- `modCokernelReflection C` preserves all finite limits (hence is exact). -/
instance instPreservesFiniteLimitsModCokernelReflection :
    PreservesFiniteLimits (modCokernelReflection C) :=
  inferInstanceAs (PreservesFiniteLimits (modExtend (𝟭 C)))

variable (C) in
/-- Canonical natural isomorphism `modYoneda ⋙ modCokernelReflection C ≅ 𝟭 C` identifying the
cokernel reflection on representable functors with `𝟭 C`. -/
@[expose] noncomputable def modYonedaCompReflectionIso :
    modYoneda ⋙ modCokernelReflection C ≅ 𝟭 C := modYonedaCompModExtendIso (𝟭 C)

/-- Canonical isomorphism `(modCokernelReflection C).obj F ≅ cokernel f` associated to any
representable presentation `hc` of `F` in `mod C`. -/
noncomputable def modCokernelReflectionPresentationIso
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) : (modCokernelReflection C).obj F ≅ cokernel f :=
  modExtendPresentationIso (𝟭 C) hc

/-- Cofork condition in `C` induced by applying `modCokernelReflection C` to a presentation `w`. -/
lemma modCokernelReflection_presentation_w
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} (w : modYoneda.map f ≫ p = 0) :
    f ≫ (modYonedaCompReflectionIso C).inv.app Y ≫ (modCokernelReflection C).map p = 0 :=
  modExtend_presentation_w (𝟭 C) w

/-- For every representable presentation `hc` of `F` in `mod C`, `(modCokernelReflection C).obj F`
is a cokernel of `f : X ⟶ Y` in `C` via
`(modYonedaCompReflectionIso C).inv.app Y ≫ (modCokernelReflection C).map p`. -/
noncomputable def isColimitModCokernelReflectionOfPresentation
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    IsColimit (CokernelCofork.ofπ
      ((modYonedaCompReflectionIso C).inv.app Y ≫ (modCokernelReflection C).map p)
      (modCokernelReflection_presentation_w w)) :=
  isColimitModExtendOfPresentation (𝟭 C) hc

/-- Composing `cokernel.π f` with the inverse of `modCokernelReflectionPresentationIso hc` equals
the canonical comparison morphism followed by `(modCokernelReflection C).map p`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_modCokernelReflectionPresentationIso_inv
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    cokernel.π f ≫ (modCokernelReflectionPresentationIso hc).inv =
      (modYonedaCompReflectionIso C).inv.app Y ≫ (modCokernelReflection C).map p :=
  cokernel_π_modExtendPresentationIso_inv (𝟭 C) hc

/-- Composing `(modCokernelReflection C).map p` with `modCokernelReflectionPresentationIso hc`
equals the canonical comparison morphism followed by `cokernel.π f`. -/
@[reassoc (attr := simp)]
lemma modCokernelReflection_map_comp_presentationIso_hom
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    (modCokernelReflection C).map p ≫ (modCokernelReflectionPresentationIso hc).hom =
      (modYonedaCompReflectionIso C).hom.app Y ≫ cokernel.π f :=
  modExtend_map_comp_modExtendPresentationIso_hom (𝟭 C) hc

private noncomputable def chosenModX (F : (isFinitelyPresentedFunctor C).FullSubcategory) : C :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1 F.property).choose

private noncomputable def chosenModY (F : (isFinitelyPresentedFunctor C).FullSubcategory) : C :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1 F.property).choose_spec.choose

private noncomputable def chosenModHom (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    chosenModX F ⟶ chosenModY F :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1 F.property).choose_spec.choose_spec.choose

private noncomputable def chosenModProj (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    modYoneda.obj (chosenModY F) ⟶ F :=
  ObjectProperty.homMk
    (isFinitelyPresentedFunctor_iff_exists_isColimit.1
      F.property).choose_spec.choose_spec.choose_spec.choose

private lemma chosenMod_w₀ (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    preadditiveYoneda.map (chosenModHom F) ≫ (chosenModProj F).hom = 0 :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1
    F.property).choose_spec.choose_spec.choose_spec.choose_spec.choose

private lemma chosenMod_w (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    modYoneda.map (chosenModHom F) ≫ chosenModProj F = 0 :=
  ObjectProperty.hom_ext _ (chosenMod_w₀ F)

private noncomputable def chosenModColimit (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    IsColimit (CokernelCofork.ofπ (chosenModProj F) (chosenMod_w F)) :=
  isColimitModYonedaCokernelCofork
    (isFinitelyPresentedFunctor_iff_exists_isColimit.1
      F.property).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some

private noncomputable def modReflectionToFun
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) {Z : C}
    (u : (modCokernelReflection C).obj F ⟶ Z) : F ⟶ modYoneda.obj Z :=
  (CokernelCofork.IsColimit.desc' hc
    (modYoneda.map ((modYonedaCompReflectionIso C).inv.app Y ≫
      (modCokernelReflection C).map p ≫ u)) (by
      rw [← modYoneda.map_comp, reassoc_of% (modCokernelReflection_presentation_w w), zero_comp,
        modYoneda.map_zero])).1

private lemma p_comp_modReflectionToFun
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) {Z : C}
    (u : (modCokernelReflection C).obj F ⟶ Z) :
    p ≫ modReflectionToFun hc u =
      modYoneda.map ((modYonedaCompReflectionIso C).inv.app Y ≫
        (modCokernelReflection C).map p ≫ u) :=
  (CokernelCofork.IsColimit.desc' hc _ _).2

private noncomputable def modReflectionInvFun
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) {Z : C}
    (φ : F ⟶ modYoneda.obj Z) : (modCokernelReflection C).obj F ⟶ Z :=
  (CokernelCofork.IsColimit.desc' (isColimitModCokernelReflectionOfPresentation hc)
    (modYoneda.preimage (p ≫ φ)) (modYoneda.map_injective (by
      rw [modYoneda.map_comp, modYoneda.map_preimage, reassoc_of% w, zero_comp,
        modYoneda.map_zero]))).1

private lemma q_comp_modReflectionInvFun
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) {Z : C}
    (φ : F ⟶ modYoneda.obj Z) :
    ((modYonedaCompReflectionIso C).inv.app Y ≫ (modCokernelReflection C).map p) ≫
      modReflectionInvFun hc φ = modYoneda.preimage (p ≫ φ) :=
  (CokernelCofork.IsColimit.desc' (isColimitModCokernelReflectionOfPresentation hc) _ _).2

private noncomputable def modReflectionHomEquiv
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) (Z : C) :
    ((modCokernelReflection C).obj F ⟶ Z) ≃ (F ⟶ modYoneda.obj Z) where
  toFun := modReflectionToFun (chosenModColimit F)
  invFun := modReflectionInvFun (chosenModColimit F)
  left_inv u := by
    apply Cofork.IsColimit.hom_ext
      (isColimitModCokernelReflectionOfPresentation (chosenModColimit F))
    rw [CokernelCofork.π_ofπ, q_comp_modReflectionInvFun]
    exact modYoneda.map_injective (by
      rw [modYoneda.map_preimage, p_comp_modReflectionToFun, Category.assoc])
  right_inv φ := by
    apply Cofork.IsColimit.hom_ext (chosenModColimit F)
    rw [CokernelCofork.π_ofπ, p_comp_modReflectionToFun, ← Category.assoc,
      q_comp_modReflectionInvFun, modYoneda.map_preimage]

private lemma p_comp_modReflectionHomEquiv
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {Y : C}
    (p : modYoneda.obj Y ⟶ F) {Z : C} (u : (modCokernelReflection C).obj F ⟶ Z) :
    p ≫ modReflectionHomEquiv F Z u =
      modYoneda.map ((modYonedaCompReflectionIso C).inv.app Y ≫
        (modCokernelReflection C).map p ≫ u) := by
  have : Epi (chosenModProj F).hom :=
    Cofork.IsColimit.epi (isColimitPreadditiveYonedaOfModYoneda (chosenModColimit F))
  obtain ⟨β, hβ₀⟩ := exists_preadditiveYoneda_map_comp_eq (chosenModProj F).hom p.hom
  have hβ : modYoneda.map β ≫ chosenModProj F = p := ObjectProperty.hom_ext _ hβ₀
  have hp₀ := p_comp_modReflectionToFun (chosenModColimit F) u
  have hnat : β ≫ (modYonedaCompReflectionIso C).inv.app (chosenModY F) =
      (modYonedaCompReflectionIso C).inv.app Y ≫
        (modCokernelReflection C).map (modYoneda.map β) :=
    (modYonedaCompReflectionIso C).inv.naturality β
  change p ≫ modReflectionToFun (chosenModColimit F) u = _
  rw [← hβ, Category.assoc, hp₀, ← modYoneda.map_comp, reassoc_of% hnat,
    ← (modCokernelReflection C).map_comp_assoc]

variable (C) in
/-- **Reflection adjunction `modCokernelReflection C ⊣ modYoneda`.** Over any abelian category `C`,
the exact cokernel reflection functor `modCokernelReflection C : mod C ⥤ C` is left adjoint to the
fully faithful Yoneda embedding `modYoneda : C ⥤ mod C`. -/
noncomputable def modCokernelReflectionAdjunction :
    modCokernelReflection C ⊣ (modYoneda : C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := modReflectionHomEquiv
      homEquiv_naturality_left_symm := fun {F' F Z} θ φ ↦ by
        apply (modReflectionHomEquiv F' Z).injective
        rw [Equiv.apply_symm_apply]
        apply Cofork.IsColimit.hom_ext (chosenModColimit F')
        rw [CokernelCofork.π_ofπ, p_comp_modReflectionHomEquiv (chosenModProj F')]
        calc
          chosenModProj F' ≫ θ ≫ φ = (chosenModProj F' ≫ θ) ≫
              modReflectionHomEquiv F Z ((modReflectionHomEquiv F Z).symm φ) := by
                rw [Category.assoc, Equiv.apply_symm_apply]
          _ = modYoneda.map ((modYonedaCompReflectionIso C).inv.app (chosenModY F') ≫
                (modCokernelReflection C).map (chosenModProj F' ≫ θ) ≫
                (modReflectionHomEquiv F Z).symm φ) :=
                p_comp_modReflectionHomEquiv (chosenModProj F' ≫ θ) _
          _ = modYoneda.map ((modYonedaCompReflectionIso C).inv.app (chosenModY F') ≫
                (modCokernelReflection C).map (chosenModProj F') ≫
                (modCokernelReflection C).map θ ≫ (modReflectionHomEquiv F Z).symm φ) := by
                rw [(modCokernelReflection C).map_comp_assoc]
      homEquiv_naturality_right := fun {F Z Z'} u g ↦ by
        apply Cofork.IsColimit.hom_ext (chosenModColimit F)
        rw [CokernelCofork.π_ofπ, p_comp_modReflectionHomEquiv (chosenModProj F)]
        calc
          modYoneda.map ((modYonedaCompReflectionIso C).inv.app (chosenModY F) ≫
              (modCokernelReflection C).map (chosenModProj F) ≫ u ≫ g)
            = modYoneda.map (((modYonedaCompReflectionIso C).inv.app (chosenModY F) ≫
                (modCokernelReflection C).map (chosenModProj F) ≫ u) ≫ g) := by
                simp only [Category.assoc]
          _ = (chosenModProj F ≫ modReflectionHomEquiv F Z u) ≫ modYoneda.map g := by
                rw [modYoneda.map_comp, ← p_comp_modReflectionHomEquiv (chosenModProj F)]
          _ = chosenModProj F ≫ modReflectionHomEquiv F Z u ≫ modYoneda.map g :=
                Category.assoc _ _ _ }

/-- Because `modYoneda : C ⥤ mod C` is full and faithful, the counit of
`modCokernelReflectionAdjunction C` is a natural isomorphism. -/
instance instIsIsoModCokernelReflectionAdjunctionCounit :
    IsIso (modCokernelReflectionAdjunction C).counit :=
  Adjunction.counit_isIso_of_R_fully_faithful (modCokernelReflectionAdjunction C)

end CokernelReflection

/-! ### Effaceable functors in `mod C`, five-way TFAE, and Serre subcategory structure -/

section EffaceablePreadditive

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The object property `eff C` on `mod C = (isFinitelyPresentedFunctor C).FullSubcategory`
cutting out finitely presented locally effaceable functors. -/
@[expose] def isEffaceableMod : ObjectProperty (isFinitelyPresentedFunctor C).FullSubcategory :=
  fun F ↦ IsLocallyEffaceable F.obj

variable {C} in
/-- Defining equation for `TauCeti.isEffaceableMod`. -/
theorem isEffaceableMod_def (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C F = IsLocallyEffaceable F.obj := rfl

variable {C} in
/-- Characterization of membership in `TauCeti.isEffaceableMod C`. -/
@[simp, grind =]
theorem isEffaceableMod_iff (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C F ↔ IsLocallyEffaceable F.obj := Iff.rfl

/-- Closure of `isEffaceableMod C` under isomorphisms in `mod C`. -/
instance instIsClosedUnderIsomorphismsIsEffaceableMod :
    (isEffaceableMod C).IsClosedUnderIsomorphisms where
  of_iso i hF := IsLocallyEffaceable.of_iso ((isFinitelyPresentedFunctor C).ι.mapIso i) hF

end EffaceablePreadditive

section EffaceableAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma epi_of_isLocallyEffaceable_of_exact
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (hF : IsLocallyEffaceable F)
    {X Y : C} (f : X ⟶ Y) (p : preadditiveYoneda.obj Y ⟶ F)
    (h : preadditiveYoneda.map f ≫ p = 0) (hex : (ShortComplex.mk _ _ h).Exact) : Epi f := by
  obtain ⟨W, e, he, hx⟩ := hF Y (p.app (op Y) (𝟙 Y))
  have hpe : p.app (op W) e = 0 := by
    have hnat : p.app (op W) ((preadditiveYoneda.obj Y).map e.op (𝟙 Y)) =
        F.map e.op (p.app (op Y) (𝟙 Y)) := NatTrans.naturality_apply p e.op (𝟙 Y)
    have hid : (preadditiveYoneda.obj Y).map e.op (𝟙 Y) = e := by
      rw [preadditiveYoneda_obj_map_apply, Quiver.Hom.unop_op, Category.comp_id]
    rw [hid] at hnat
    exact hnat.trans hx
  obtain ⟨u, hu⟩ := (exact_preadditiveYoneda_map_iff f p h).1 hex e hpe
  have : Epi (u ≫ f) := hu.symm ▸ he
  exact epi_of_epi u f

private lemma isLocallyEffaceable_of_epi_presentation
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} {X Y : C} (f : X ⟶ Y) [Epi f]
    (p : preadditiveYoneda.obj Y ⟶ F) [Epi p]
    (h : preadditiveYoneda.map f ≫ p = 0) : IsLocallyEffaceable F := by
  intro Z x
  obtain ⟨g : Z ⟶ Y, rfl⟩ :=
    (AddCommGrpCat.epi_iff_surjective (p.app (op Z))).1 inferInstance x
  have : Epi (pullback.snd f g) := Abelian.epi_pullback_of_epi_f f g
  refine ⟨pullback f g, pullback.snd f g, inferInstance, ?_⟩
  have hnat : p.app (op (pullback f g))
      ((preadditiveYoneda.obj Y).map (pullback.snd f g).op g) =
      F.map (pullback.snd f g).op (p.app (op Z) g) :=
    NatTrans.naturality_apply p (pullback.snd f g).op g
  have hmap : (preadditiveYoneda.obj Y).map (pullback.snd f g).op g =
      (preadditiveYoneda.map f).app (op (pullback f g)) (pullback.fst f g) :=
    (pullback.condition (f := f) (g := g)).symm
  have hzero_gen (y : (preadditiveYoneda.obj X).obj (op (pullback f g))) :
      (0 : preadditiveYoneda.obj X ⟶ F).app (op (pullback f g)) y = 0 := by simp
  have hzero : p.app (op (pullback f g))
      ((preadditiveYoneda.map f).app (op (pullback f g)) (pullback.fst f g)) = 0 :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((congrArg (fun α ↦ α.app (op (pullback f g)) (pullback.fst f g)) h).trans (hzero_gen _))
  exact hnat.symm.trans ((congrArg (p.app (op (pullback f g))) hmap).trans hzero)

/-- A finitely presented functor `F : mod C` is effaceable if and only if in **every** exact
presentation `preadditiveYoneda.obj X ⟶ preadditiveYoneda.obj Y ⟶ F.obj ⟶ 0`, the presenting
morphism `f : X ⟶ Y` is an epimorphism in `C`. -/
theorem isEffaceableMod_iff_forall_epi_presentation
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C F ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (p : preadditiveYoneda.obj Y ⟶ F.obj)
        (h : preadditiveYoneda.map f ≫ p = 0),
        Epi p → (ShortComplex.mk _ _ h).Exact → Epi f := by
  refine ⟨fun hF _ _ f p h _ hex ↦ epi_of_isLocallyEffaceable_of_exact hF f p h hex, fun hall ↦ ?_⟩
  obtain ⟨X, Y, f, p, h, hp, hex⟩ := isFinitelyPresentedFunctor_def.1 F.property
  have : Epi f := hall f p h hp hex
  exact isLocallyEffaceable_of_epi_presentation f p h

/-- A finitely presented functor `F : mod C` is effaceable if and only if it admits **some** exact
presentation `preadditiveYoneda.obj X ⟶ preadditiveYoneda.obj Y ⟶ F.obj ⟶ 0` in which `f : X ⟶ Y`
is an epimorphism in `C`. -/
theorem isEffaceableMod_iff_exists_epi_presentation
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C F ↔
      ∃ (X Y : C) (f : X ⟶ Y) (p : preadditiveYoneda.obj Y ⟶ F.obj)
        (h : preadditiveYoneda.map f ≫ p = 0),
        Epi f ∧ Epi p ∧ (ShortComplex.mk _ _ h).Exact := by
  refine ⟨fun hF ↦ ?_, fun ⟨_, _, f, p, h, _, _, _⟩ ↦ isLocallyEffaceable_of_epi_presentation f p h⟩
  obtain ⟨X, Y, f, p, h, hp, hex⟩ := isFinitelyPresentedFunctor_def.1 F.property
  exact ⟨X, Y, f, p, h, epi_of_isLocallyEffaceable_of_exact hF f p h hex, hp, hex⟩

/-- Colimit cofork version of `isEffaceableMod_iff_exists_epi_presentation` inside `mod C`: `F` is
effaceable if and only if `F` is a cokernel of `modYoneda.map f` for an epimorphism `f : X ⟶ Y`. -/
theorem isEffaceableMod_iff_exists_epi_modYoneda_presentation
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C F ↔
      ∃ (X Y : C) (f : X ⟶ Y) (p : modYoneda.obj Y ⟶ F) (w : modYoneda.map f ≫ p = 0),
        Epi f ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)) := by
  rw [isEffaceableMod_iff_exists_epi_presentation]
  constructor
  · rintro ⟨X, Y, f, p, h, hf, _, hex⟩
    exact ⟨X, Y, f, ObjectProperty.homMk p, ObjectProperty.hom_ext _ h, hf,
      ⟨isColimitModYonedaCokernelCofork hex.gIsCokernel⟩⟩
  · rintro ⟨X, Y, f, p, w, hf, ⟨hc⟩⟩
    let hc₀ := isColimitPreadditiveYonedaOfModYoneda hc
    have hw₀ : preadditiveYoneda.map f ≫ p.hom = 0 := by
      simpa using (isFinitelyPresentedFunctor C).ι.congr_map w
    exact ⟨X, Y, f, p.hom, hw₀, hf, Cofork.IsColimit.epi hc₀,
      ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ hw₀) hc₀⟩

/-- A finitely presented functor `F : mod C` is effaceable if and only if its cokernel reflection
`(modCokernelReflection C).obj F` is a zero object in `C`. -/
theorem isEffaceableMod_iff_isZero_modCokernelReflection
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C F ↔ IsZero ((modCokernelReflection C).obj F) := by
  let hc := chosenModColimit F
  let hc₀ := isColimitPreadditiveYonedaOfModYoneda hc
  let e := modCokernelReflectionPresentationIso hc
  have hepi_p : Epi (chosenModProj F).hom := Cofork.IsColimit.epi hc₀
  constructor
  · intro hF
    have : Epi (chosenModHom F) :=
      (isEffaceableMod_iff_forall_epi_presentation F).1 hF (chosenModHom F) (chosenModProj F).hom
        (chosenMod_w₀ F) hepi_p
        (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ (chosenMod_w₀ F)) hc₀)
    exact IsZero.of_iso (isZero_cokernel_of_epi (chosenModHom F)) e
  · intro h0
    have : Epi (chosenModHom F) :=
      Preadditive.epi_of_isZero_cokernel _ (IsZero.of_iso h0 e.symm)
    exact isLocallyEffaceable_of_epi_presentation (chosenModHom F) (chosenModProj F).hom
      (chosenMod_w₀ F)

/-- A finitely presented functor `F : mod C` is effaceable if and only if `F ⟶ modYoneda.obj Z`
is a subsingleton for every `Z : C`. -/
theorem isEffaceableMod_iff_forall_subsingleton_hom_modYoneda
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C F ↔ ∀ Z : C, Subsingleton (F ⟶ modYoneda.obj Z) := by
  rw [isEffaceableMod_iff_isZero_modCokernelReflection]
  let adj := modCokernelReflectionAdjunction C
  refine ⟨fun h0 Z ↦ (adj.homEquiv F Z).subsingleton_congr.1
    ⟨fun a b ↦ (h0.eq_of_src a 0).trans (h0.eq_of_src b 0).symm⟩, fun hsub ↦ ?_⟩
  have hL : Subsingleton ((modCokernelReflection C).obj F ⟶ (modCokernelReflection C).obj F) :=
    (adj.homEquiv F ((modCokernelReflection C).obj F)).subsingleton_congr.2 (hsub _)
  exact (IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)

/-- Zero-morphism form of `isEffaceableMod_iff_forall_subsingleton_hom_modYoneda`: `F : mod C` is
effaceable if and only if every morphism `F ⟶ modYoneda.obj Z` vanishes. -/
theorem isEffaceableMod_iff_forall_hom_modYoneda_eq_zero
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C F ↔ ∀ (Z : C) (φ : F ⟶ modYoneda.obj Z), φ = 0 := by
  rw [isEffaceableMod_iff_forall_subsingleton_hom_modYoneda]
  exact ⟨fun h Z φ ↦ (h Z).elim φ 0, fun h Z ↦ ⟨fun φ ψ ↦ (h Z φ).trans (h Z ψ).symm⟩⟩

/-- **Five-way characterization of effaceable functors in `mod C`.** For an abelian category `C`
and `F : (isFinitelyPresentedFunctor C).FullSubcategory`, local effaceability, existence of an
epimorphic presentation, epimorphicity of every presentation, vanishing under
`modCokernelReflection C`, and vanishing of `Hom(F, modYoneda.obj Z)` for all `Z : C` are
equivalent. -/
theorem tfae_isEffaceableMod (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    List.TFAE
      [ isEffaceableMod C F
      , ∃ (X Y : C) (f : X ⟶ Y) (p : preadditiveYoneda.obj Y ⟶ F.obj)
          (h : preadditiveYoneda.map f ≫ p = 0),
          Epi f ∧ Epi p ∧ (ShortComplex.mk _ _ h).Exact
      , ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (p : preadditiveYoneda.obj Y ⟶ F.obj)
          (h : preadditiveYoneda.map f ≫ p = 0),
          Epi p → (ShortComplex.mk _ _ h).Exact → Epi f
      , IsZero ((modCokernelReflection C).obj F)
      , ∀ Z : C, Subsingleton (F ⟶ modYoneda.obj Z) ] := by
  tfae_have 1 ↔ 2 := isEffaceableMod_iff_exists_epi_presentation F
  tfae_have 1 ↔ 3 := isEffaceableMod_iff_forall_epi_presentation F
  tfae_have 1 ↔ 4 := isEffaceableMod_iff_isZero_modCokernelReflection F
  tfae_have 1 ↔ 5 := isEffaceableMod_iff_forall_subsingleton_hom_modYoneda F
  tfae_finish

variable (C) in
/-- Over an abelian category `C`, `isEffaceableMod C` equals `(modCokernelReflection C).kernel`. -/
theorem isEffaceableMod_eq_kernel_modCokernelReflection :
    isEffaceableMod C = (modCokernelReflection C).kernel := by
  ext F; exact isEffaceableMod_iff_isZero_modCokernelReflection F

/-- Over an abelian category `C`, `isEffaceableMod C` is a Serre subcategory (`IsSerreClass`) of
`mod C = (isFinitelyPresentedFunctor C).FullSubcategory`. -/
instance instIsSerreClassIsEffaceableMod : (isEffaceableMod C).IsSerreClass := by
  rw [isEffaceableMod_eq_kernel_modCokernelReflection C]; infer_instance

end EffaceableAbelian

/-! ### Auslander's formula via Bousfield–Serre localization -/

section AuslanderFormula

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Bousfield–Serre localization property of `modCokernelReflection C`.** The exact functor
`modCokernelReflection C : mod C ⥤ C` exhibits `C` as the localization of `mod C` with respect to
`(isEffaceableMod C).isoModSerre`. -/
instance instIsLocalizationModCokernelReflection :
    (modCokernelReflection C).IsLocalization (isEffaceableMod C).isoModSerre := by
  have hloc := Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint
    (modCokernelReflectionAdjunction C)
  convert hloc using 2
  exact isEffaceableMod_eq_kernel_modCokernelReflection C

/-- A morphism `θ : F ⟶ G` in `mod C` is inverted by `modCokernelReflection C` if and only if `θ`
belongs to `(isEffaceableMod C).isoModSerre`. -/
theorem isIso_modCokernelReflection_map_iff_isoModSerre
    {F G : (isFinitelyPresentedFunctor C).FullSubcategory} (θ : F ⟶ G) :
    IsIso ((modCokernelReflection C).map θ) ↔ (isEffaceableMod C).isoModSerre θ :=
  ObjectProperty.SerreClassLocalization.isIso_map_iff
    (modCokernelReflection C) (isEffaceableMod C) θ

/-- Kernel-cokernel characterization of morphisms in `mod C` inverted by `modCokernelReflection C`:
`L(θ)` is an isomorphism if and only if `kernel θ` and `cokernel θ` are both effaceable. -/
theorem isIso_modCokernelReflection_map_iff
    {F G : (isFinitelyPresentedFunctor C).FullSubcategory} (θ : F ⟶ G) :
    IsIso ((modCokernelReflection C).map θ) ↔
      isEffaceableMod C (kernel θ) ∧ isEffaceableMod C (cokernel θ) := by
  rw [isIso_modCokernelReflection_map_iff_isoModSerre, ObjectProperty.isoModSerre_iff,
    ObjectProperty.monoModSerre_iff, ObjectProperty.epiModSerre_iff]

/-- Canonical `Abelian` category structure on `(isEffaceableMod C).isoModSerre.Localization`. -/
noncomputable instance instAbelianEffaceableLocalization :
    Abelian (isEffaceableMod C).isoModSerre.Localization :=
  ObjectProperty.SerreClassLocalization.abelian
    (isEffaceableMod C).isoModSerre.Q (isEffaceableMod C)

/-- The localization functor `(isEffaceableMod C).isoModSerre.Q` preserves finite limits. -/
instance instPreservesFiniteLimitsEffaceableQ :
    PreservesFiniteLimits (isEffaceableMod C).isoModSerre.Q :=
  ObjectProperty.SerreClassLocalization.preservesFiniteLimits
    (isEffaceableMod C).isoModSerre.Q (isEffaceableMod C)

/-- The localization functor `(isEffaceableMod C).isoModSerre.Q` preserves finite colimits. -/
instance instPreservesFiniteColimitsEffaceableQ :
    PreservesFiniteColimits (isEffaceableMod C).isoModSerre.Q :=
  ObjectProperty.SerreClassLocalization.preservesFiniteColimits
    (isEffaceableMod C).isoModSerre.Q (isEffaceableMod C)

variable (C) in
/-- **Auslander's formula.** For every abelian category `C`, the exact cokernel reflection
`modCokernelReflection C : mod C ⥤ C` descends to an additive equivalence of abelian categories
`(isEffaceableMod C).isoModSerre.Localization ≌ C` (`mod C / eff C ≌ C`). -/
@[expose] noncomputable def auslanderFormulaEquivalence :
    (isEffaceableMod C).isoModSerre.Localization ≌ C :=
  Localization.equivalenceFromModel (modCokernelReflection C) (isEffaceableMod C).isoModSerre

/-- Defining equation for `TauCeti.auslanderFormulaEquivalence`. -/
theorem auslanderFormulaEquivalence_def :
    auslanderFormulaEquivalence C =
      Localization.equivalenceFromModel
        (modCokernelReflection C) (isEffaceableMod C).isoModSerre := rfl

variable (C) in
/-- Canonical factorization isomorphism identifying
`(isEffaceableMod C).isoModSerre.Q ⋙ (auslanderFormulaEquivalence C).functor` with
`modCokernelReflection C`. -/
noncomputable def qCompAuslanderFormulaIso :
    (isEffaceableMod C).isoModSerre.Q ⋙ (auslanderFormulaEquivalence C).functor ≅
      modCokernelReflection C :=
  Localization.qCompEquivalenceFromModelFunctorIso
    (modCokernelReflection C) (isEffaceableMod C).isoModSerre

/-- Additivity of `(auslanderFormulaEquivalence C).functor` in Auslander's formula. -/
instance instAdditiveAuslanderFormulaFunctor :
    (auslanderFormulaEquivalence C).functor.Additive :=
  (Localization.functor_additive_iff
    (isEffaceableMod C).isoModSerre.Q (isEffaceableMod C).isoModSerre
    (auslanderFormulaEquivalence C).functor).2
    (Functor.additive_of_iso (qCompAuslanderFormulaIso C).symm)

/-- Additivity of `(auslanderFormulaEquivalence C).inverse` in Auslander's formula. -/
instance instAdditiveAuslanderFormulaInverse :
    (auslanderFormulaEquivalence C).inverse.Additive := inferInstance

/-- Exactness (finite-limit preservation) of `(auslanderFormulaEquivalence C).functor`. -/
instance instPreservesFiniteLimitsAuslanderFormulaFunctor :
    PreservesFiniteLimits (auslanderFormulaEquivalence C).functor := inferInstance

/-- Exactness (finite-colimit preservation) of `(auslanderFormulaEquivalence C).functor`. -/
instance instPreservesFiniteColimitsAuslanderFormulaFunctor :
    PreservesFiniteColimits (auslanderFormulaEquivalence C).functor := inferInstance

end AuslanderFormula

end TauCeti
