module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.Basic

/-!
# Cokernel Extension of Additive Functors Along `modYoneda`

Let `C` be a preadditive category and `(TauCeti.isFinitelyPresentedFunctor C).FullSubcategory`
(`mod C`) the category of finitely presented contravariant additive functors `Cᵒᵖ ⥤ AddCommGrpCat`,
equipped with the Yoneda embedding `TauCeti.modYoneda : C ⥤ mod C`. This module constructs the
presentation-based cokernel extension `TauCeti.modExtend Φ : mod C ⥤ D` of an additive functor
`Φ : C ⥤ D` into any preadditive category `D` with cokernels, without assuming binary biproducts
in `C`.

## Main declarations

- `TauCeti.descModYonedaNatTrans`, `TauCeti.whiskerLeft_modYoneda_descModYonedaNatTrans`,
  `TauCeti.modExtend_natTrans_ext`: extension and uniqueness of natural transformations out of
  `mod C` determined on `modYoneda`.
- `TauCeti.modExtend`, `TauCeti.instAdditiveModExtend`: the cokernel extension `mod C ⥤ D` of an
  additive functor `Φ : C ⥤ D` into a preadditive category `D` with cokernels, and its
  `Functor.Additive` instance.
- `TauCeti.modExtendPresentationIso`, `TauCeti.cokernel_π_modExtendPresentationIso_inv_map_hom`,
  `TauCeti.modYonedaCompModExtendIso`, `TauCeti.modYonedaCompModExtendIso_inv_app_comp_map_hom`,
  `TauCeti.cokernel_π_modExtendPresentationIso_inv`,
  `TauCeti.modExtend_map_comp_modExtendPresentationIso_hom`,
  `TauCeti.isColimitModExtendOfPresentation`,
  `TauCeti.preservesColimit_modYoneda_map_modExtend`: presentation-independent colimit cokernel
  coforks, canonical natural isomorphism `modYoneda ⋙ modExtend Φ ≅ Φ`, and preservation of
  cokernels of representable morphisms.
- `TauCeti.modExtendNatTrans`, `TauCeti.whiskerLeft_modYoneda_modExtendNatTrans`,
  `TauCeti.cokernel_π_modExtendPresentationIso_inv_natTrans_hom`,
  `TauCeti.modExtendNatTrans_id`, `TauCeti.modExtendNatTrans_comp`,
  `TauCeti.modExtendNatTrans_zero`, `TauCeti.modExtendNatTrans_add`: functoriality and additivity
  of `modExtend` on natural transformations.
- `TauCeti.modExtendCompModYonedaIso`,
  `TauCeti.whiskerLeft_modYoneda_modExtendCompModYonedaIso_hom`,
  `TauCeti.whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv`: canonical reconstruction
  `modExtend (modYoneda ⋙ Ψ) ≅ Ψ` for additive functors `Ψ : mod C ⥤ D` preserving cokernels of
  representable morphisms.
-/

public section

universe v v' u u'

open CategoryTheory Limits Opposite

namespace TauCeti

section PresentationsAndExtension

variable {C : Type u} [Category.{v} C] [Preadditive C]

private noncomputable def chosenPresX (F : (isFinitelyPresentedFunctor C).FullSubcategory) : C :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1 F.property).choose

private noncomputable def chosenPresY (F : (isFinitelyPresentedFunctor C).FullSubcategory) : C :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1 F.property).choose_spec.choose

private noncomputable def chosenPresHom (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    chosenPresX F ⟶ chosenPresY F :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1 F.property).choose_spec.choose_spec.choose

private noncomputable def chosenPresProj (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    preadditiveYoneda.obj (chosenPresY F) ⟶ F.obj :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1
    F.property).choose_spec.choose_spec.choose_spec.choose

private lemma chosenPres_w (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    preadditiveYoneda.map (chosenPresHom F) ≫ chosenPresProj F = 0 :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1
    F.property).choose_spec.choose_spec.choose_spec.choose_spec.choose

private noncomputable def chosenPresIsColimit (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    IsColimit (CokernelCofork.ofπ (chosenPresProj F) (chosenPres_w F)) :=
  (isFinitelyPresentedFunctor_iff_exists_isColimit.1
    F.property).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some

private instance epi_chosenPresProj (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    Epi (chosenPresProj F) := Cofork.IsColimit.epi (chosenPresIsColimit F)

private noncomputable def chosenModIsColimit (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    IsColimit (CokernelCofork.ofπ (f := modYoneda.map (chosenPresHom F))
      (ObjectProperty.homMk (chosenPresProj F) : modYoneda.obj (chosenPresY F) ⟶ F)
      (ObjectProperty.hom_ext _ (chosenPres_w F))) :=
  isColimitModYonedaCokernelCofork (chosenPresIsColimit F)

private lemma modYoneda_w_hom {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C}
    {f : X ⟶ Y} {p : modYoneda.obj Y ⟶ F} (w : modYoneda.map f ≫ p = 0) :
    preadditiveYoneda.map f ≫ p.hom = 0 := by
  simpa using (isFinitelyPresentedFunctor C).ι.congr_map w

private lemma exists_comp_eq_of_preadditiveYoneda_map_comp_eq_zero
    {W X Y : C} {g : W ⟶ Y} {f : X ⟶ Y} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {p : preadditiveYoneda.obj Y ⟶ F} {w : preadditiveYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) (h : preadditiveYoneda.map g ≫ p = 0) :
    ∃ x : W ⟶ X, x ≫ f = g :=
  (exact_preadditiveYoneda_map_iff f p w).1 (ShortComplex.exact_of_g_is_cokernel _ hc) g
    ((preadditiveYoneda_map_comp_eq_zero_iff g p).1 h)

section TargetPreadditive

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

private noncomputable def descModYonedaSub
    {Ψ Ψ' : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D}
    [Ψ.PreservesZeroMorphisms] [Ψ'.PreservesZeroMorphisms]
    (hΨ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ)
    (γ : modYoneda ⋙ Ψ ⟶ modYoneda ⋙ Ψ') (F : (isFinitelyPresentedFunctor C).FullSubcategory) :=
  let pF : modYoneda.obj (chosenPresY F) ⟶ F := ObjectProperty.homMk (chosenPresProj F)
  let := hΨ (chosenPresHom F)
  CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _ (chosenModIsColimit F) Ψ)
    (γ.app (chosenPresY F) ≫ Ψ'.map pF) (by
      have hnat := γ.naturality (chosenPresHom F)
      have hwF : modYoneda.map (chosenPresHom F) ≫ pF = 0 :=
        ObjectProperty.hom_ext _ (chosenPres_w F)
      rw [reassoc_of% hnat, ← Ψ'.map_comp, hwF, Ψ'.map_zero, comp_zero])

/-- Extend a natural transformation `γ : modYoneda ⋙ Ψ ⟶ modYoneda ⋙ Ψ'` across `modYoneda`
whenever `Ψ` preserves zero morphisms and cokernels of morphisms in the image of `modYoneda` and
`Ψ'` preserves zero morphisms. -/
noncomputable def descModYonedaNatTrans
    {Ψ Ψ' : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D}
    [Ψ.PreservesZeroMorphisms] [Ψ'.PreservesZeroMorphisms]
    (hΨ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ)
    (γ : modYoneda ⋙ Ψ ⟶ modYoneda ⋙ Ψ') : Ψ ⟶ Ψ' where
  app F := (descModYonedaSub hΨ γ F).1
  naturality {F G} θ := by
    let pF : modYoneda.obj (chosenPresY F) ⟶ F := ObjectProperty.homMk (chosenPresProj F)
    let pG : modYoneda.obj (chosenPresY G) ⟶ G := ObjectProperty.homMk (chosenPresProj G)
    have := hΨ (chosenPresHom F)
    have : Epi (Ψ.map pF) :=
      Cofork.IsColimit.epi (CokernelCofork.mapIsColimit _ (chosenModIsColimit F) Ψ)
    obtain ⟨β, hβ⟩ := exists_preadditiveYoneda_map_comp_eq (chosenPresProj G)
      (chosenPresProj F ≫ θ.hom)
    have hβ_mod : modYoneda.map β ≫ pG = pF ≫ θ := ObjectProperty.hom_ext _ hβ
    have hF : Ψ.map pF ≫ (descModYonedaSub hΨ γ F).1 = γ.app (chosenPresY F) ≫ Ψ'.map pF :=
      (descModYonedaSub hΨ γ F).2
    have hG : Ψ.map pG ≫ (descModYonedaSub hΨ γ G).1 = γ.app (chosenPresY G) ≫ Ψ'.map pG :=
      (descModYonedaSub hΨ γ G).2
    rw [← cancel_epi (Ψ.map pF), ← Ψ.map_comp_assoc, ← hβ_mod, Ψ.map_comp_assoc, hG,
      reassoc_of% hF, ← Ψ'.map_comp, ← hβ_mod, Ψ'.map_comp, reassoc_of% (γ.naturality β)]

/-- Whiskering `descModYonedaNatTrans hΨ γ` on the left with `modYoneda` recovers `γ`. -/
@[simp]
lemma whiskerLeft_modYoneda_descModYonedaNatTrans
    {Ψ Ψ' : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D}
    [Ψ.PreservesZeroMorphisms] [Ψ'.PreservesZeroMorphisms]
    (hΨ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ)
    (γ : modYoneda ⋙ Ψ ⟶ modYoneda ⋙ Ψ') :
    Functor.whiskerLeft modYoneda (descModYonedaNatTrans hΨ γ) = γ := by
  ext Y
  let F := modYoneda.obj Y
  let pF : modYoneda.obj (chosenPresY F) ⟶ F := ObjectProperty.homMk (chosenPresProj F)
  have := hΨ (chosenPresHom F)
  have : Epi (Ψ.map pF) :=
    Cofork.IsColimit.epi (CokernelCofork.mapIsColimit _ (chosenModIsColimit F) Ψ)
  obtain ⟨u, hu⟩ := modYoneda.map_surjective pF
  rw [← cancel_epi (Ψ.map pF)]
  change Ψ.map pF ≫ (descModYonedaSub hΨ γ F).1 = Ψ.map pF ≫ γ.app Y
  have hfac : Ψ.map pF ≫ (descModYonedaSub hΨ γ F).1 = γ.app (chosenPresY F) ≫ Ψ'.map pF :=
    (descModYonedaSub hΨ γ F).2
  have hnat : Ψ.map (modYoneda.map u) ≫ γ.app Y =
      γ.app (chosenPresY F) ≫ Ψ'.map (modYoneda.map u) := γ.naturality u
  rw [hfac, ← hu, hnat]

/-- Two natural transformations `α, β : Ψ ⟶ Ψ'` out of `mod C` agree if and only if they agree
after precomposition with `modYoneda`, whenever `Ψ` preserves zero morphisms and cokernels of
morphisms in the image of `modYoneda`. -/
theorem modExtend_natTrans_ext
    {Ψ Ψ' : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D} [Ψ.PreservesZeroMorphisms]
    (hΨ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ)
    {α β : Ψ ⟶ Ψ'} :
    α = β ↔ Functor.whiskerLeft modYoneda α = Functor.whiskerLeft modYoneda β := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext F
  let pF : modYoneda.obj (chosenPresY F) ⟶ F := ObjectProperty.homMk (chosenPresProj F)
  have := hΨ (chosenPresHom F)
  have : Epi (Ψ.map pF) :=
    Cofork.IsColimit.epi (CokernelCofork.mapIsColimit _ (chosenModIsColimit F) Ψ)
  rw [← cancel_epi (Ψ.map pF), α.naturality pF, β.naturality pF]
  have happ : α.app (modYoneda.obj (chosenPresY F)) = β.app (modYoneda.obj (chosenPresY F)) :=
    congrArg (fun η ↦ η.app (chosenPresY F)) h
  rw [happ]

end TargetPreadditive

section HasCokernels

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCokernels D]

private lemma presentation_lift_w (Φ : C ⥤ D) {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {p₁ : preadditiveYoneda.obj Y₁ ⟶ F}
    (w₁ : preadditiveYoneda.map f₁ ≫ p₁ = 0)
    {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {p₂ : preadditiveYoneda.obj Y₂ ⟶ G}
    {w₂ : preadditiveYoneda.map f₂ ≫ p₂ = 0} (hc₂ : IsColimit (CokernelCofork.ofπ p₂ w₂))
    {θ : F ⟶ G} {β : Y₁ ⟶ Y₂} (hβ : preadditiveYoneda.map β ≫ p₂ = p₁ ≫ θ) :
    Φ.map f₁ ≫ Φ.map β ≫ cokernel.π (Φ.map f₂) = 0 := by
  obtain ⟨α, hα⟩ := exists_comp_eq_of_preadditiveYoneda_map_comp_eq_zero hc₂ (g := f₁ ≫ β)
    (by rw [Functor.map_comp, Category.assoc, hβ, ← Category.assoc, w₁, zero_comp])
  rw [← Φ.map_comp_assoc, ← hα, Φ.map_comp_assoc, cokernel.condition, comp_zero]

private lemma presentation_lift_unique (Φ : C ⥤ D) [Φ.Additive] {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {Y₁ : C} {p₁ : preadditiveYoneda.obj Y₁ ⟶ F}
    {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {p₂ : preadditiveYoneda.obj Y₂ ⟶ G}
    {w₂ : preadditiveYoneda.map f₂ ≫ p₂ = 0} (hc₂ : IsColimit (CokernelCofork.ofπ p₂ w₂))
    {θ : F ⟶ G} {β β' : Y₁ ⟶ Y₂} (hβ : preadditiveYoneda.map β ≫ p₂ = p₁ ≫ θ)
    (hβ' : preadditiveYoneda.map β' ≫ p₂ = p₁ ≫ θ) :
    Φ.map β ≫ cokernel.π (Φ.map f₂) = Φ.map β' ≫ cokernel.π (Φ.map f₂) := by
  obtain ⟨s, hs⟩ := exists_comp_eq_of_preadditiveYoneda_map_comp_eq_zero hc₂ (g := β - β')
    (by rw [Functor.map_sub, Preadditive.sub_comp, hβ, hβ', sub_self])
  rw [← sub_eq_zero, ← Preadditive.sub_comp, ← Φ.map_sub, ← hs, Φ.map_comp_assoc,
    cokernel.condition, comp_zero]

private noncomputable def presentationMap (Φ : C ⥤ D) {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {p₁ : preadditiveYoneda.obj Y₁ ⟶ F}
    (w₁ : preadditiveYoneda.map f₁ ≫ p₁ = 0)
    {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {p₂ : preadditiveYoneda.obj Y₂ ⟶ G}
    {w₂ : preadditiveYoneda.map f₂ ≫ p₂ = 0} (hc₂ : IsColimit (CokernelCofork.ofπ p₂ w₂))
    (θ : F ⟶ G) : cokernel (Φ.map f₁) ⟶ cokernel (Φ.map f₂) :=
  have : Epi p₂ := Cofork.IsColimit.epi hc₂
  let hlift := exists_preadditiveYoneda_map_comp_eq p₂ (p₁ ≫ θ)
  cokernel.desc (Φ.map f₁) (Φ.map hlift.choose ≫ cokernel.π (Φ.map f₂))
    (presentation_lift_w Φ w₁ hc₂ hlift.choose_spec)

private lemma cokernel_π_presentationMap (Φ : C ⥤ D) [Φ.Additive] {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {p₁ : preadditiveYoneda.obj Y₁ ⟶ F}
    (w₁ : preadditiveYoneda.map f₁ ≫ p₁ = 0)
    {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {p₂ : preadditiveYoneda.obj Y₂ ⟶ G}
    {w₂ : preadditiveYoneda.map f₂ ≫ p₂ = 0} (hc₂ : IsColimit (CokernelCofork.ofπ p₂ w₂))
    {θ : F ⟶ G} {β : Y₁ ⟶ Y₂} (hβ : preadditiveYoneda.map β ≫ p₂ = p₁ ≫ θ) :
    cokernel.π (Φ.map f₁) ≫ presentationMap Φ w₁ hc₂ θ = Φ.map β ≫ cokernel.π (Φ.map f₂) := by
  have : Epi p₂ := Cofork.IsColimit.epi hc₂
  dsimp [presentationMap]
  rw [cokernel.π_desc]
  exact presentation_lift_unique Φ hc₂
    (exists_preadditiveYoneda_map_comp_eq p₂ (p₁ ≫ θ)).choose_spec hβ

private lemma presentationMap_id (Φ : C ⥤ D) [Φ.Additive] {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {X Y : C} {f : X ⟶ Y} {p : preadditiveYoneda.obj Y ⟶ F}
    {w : preadditiveYoneda.map f ≫ p = 0} (hc : IsColimit (CokernelCofork.ofπ p w)) :
    presentationMap Φ w hc (𝟙 F) = 𝟙 (cokernel (Φ.map f)) :=
  coequalizer.hom_ext <| by
    rw [cokernel_π_presentationMap Φ w hc (β := 𝟙 Y) (by simp), Φ.map_id, Category.id_comp,
      Category.comp_id]

private lemma presentationMap_comp (Φ : C ⥤ D) [Φ.Additive] {F G H : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {p₁ : preadditiveYoneda.obj Y₁ ⟶ F}
    (w₁ : preadditiveYoneda.map f₁ ≫ p₁ = 0)
    {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {p₂ : preadditiveYoneda.obj Y₂ ⟶ G}
    {w₂ : preadditiveYoneda.map f₂ ≫ p₂ = 0} (hc₂ : IsColimit (CokernelCofork.ofπ p₂ w₂))
    {X₃ Y₃ : C} {f₃ : X₃ ⟶ Y₃} {p₃ : preadditiveYoneda.obj Y₃ ⟶ H}
    {w₃ : preadditiveYoneda.map f₃ ≫ p₃ = 0} (hc₃ : IsColimit (CokernelCofork.ofπ p₃ w₃))
    (θ : F ⟶ G) (θ' : G ⟶ H) :
    presentationMap Φ w₁ hc₃ (θ ≫ θ') =
      presentationMap Φ w₁ hc₂ θ ≫ presentationMap Φ w₂ hc₃ θ' := by
  have : Epi p₂ := Cofork.IsColimit.epi hc₂
  have : Epi p₃ := Cofork.IsColimit.epi hc₃
  obtain ⟨β, hβ⟩ := exists_preadditiveYoneda_map_comp_eq p₂ (p₁ ≫ θ)
  obtain ⟨γ, hγ⟩ := exists_preadditiveYoneda_map_comp_eq p₃ (p₂ ≫ θ')
  apply coequalizer.hom_ext
  rw [cokernel_π_presentationMap Φ w₁ hc₃ (β := β ≫ γ)
      (by rw [Functor.map_comp, Category.assoc, hγ, ← Category.assoc, hβ, Category.assoc]),
    ← Category.assoc, cokernel_π_presentationMap Φ w₁ hc₂ hβ, Category.assoc,
    cokernel_π_presentationMap Φ w₂ hc₃ hγ, Φ.map_comp, Category.assoc]

private lemma presentationMap_add (Φ : C ⥤ D) [Φ.Additive] {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {p₁ : preadditiveYoneda.obj Y₁ ⟶ F}
    (w₁ : preadditiveYoneda.map f₁ ≫ p₁ = 0)
    {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {p₂ : preadditiveYoneda.obj Y₂ ⟶ G}
    {w₂ : preadditiveYoneda.map f₂ ≫ p₂ = 0} (hc₂ : IsColimit (CokernelCofork.ofπ p₂ w₂))
    (θ θ' : F ⟶ G) :
    presentationMap Φ w₁ hc₂ (θ + θ') =
      presentationMap Φ w₁ hc₂ θ + presentationMap Φ w₁ hc₂ θ' := by
  have : Epi p₂ := Cofork.IsColimit.epi hc₂
  obtain ⟨β, hβ⟩ := exists_preadditiveYoneda_map_comp_eq p₂ (p₁ ≫ θ)
  obtain ⟨β', hβ'⟩ := exists_preadditiveYoneda_map_comp_eq p₂ (p₁ ≫ θ')
  apply coequalizer.hom_ext
  rw [Preadditive.comp_add, cokernel_π_presentationMap Φ w₁ hc₂ hβ,
    cokernel_π_presentationMap Φ w₁ hc₂ hβ',
    cokernel_π_presentationMap Φ w₁ hc₂ (β := β + β')
      (by rw [Functor.map_add, Preadditive.add_comp, hβ, hβ', Preadditive.comp_add]),
    Φ.map_add, Preadditive.add_comp]

/-- The **cokernel extension** $\widehat{\Phi} : \mathrm{mod}\,C \to D$ of an additive functor
`Φ : C ⥤ D` into a preadditive category `D` with cokernels, sending a finitely presented functor
presented by `f : X ⟶ Y` to `cokernel (Φ.map f)`. -/
noncomputable def modExtend (Φ : C ⥤ D) [Φ.Additive] :
    (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D where
  obj F := cokernel (Φ.map (chosenPresHom F))
  map {F G} θ := presentationMap Φ (chosenPres_w F) (chosenPresIsColimit G) θ.hom
  map_id F := presentationMap_id Φ (chosenPresIsColimit F)
  map_comp {F G H} θ θ' :=
    presentationMap_comp Φ (chosenPres_w F) (chosenPresIsColimit G) (chosenPresIsColimit H)
      θ.hom θ'.hom

/-- The cokernel extension `modExtend Φ` of an additive functor `Φ : C ⥤ D` is additive. -/
instance instAdditiveModExtend (Φ : C ⥤ D) [Φ.Additive] : (modExtend Φ).Additive where
  map_add {F G θ θ'} :=
    presentationMap_add Φ (chosenPres_w F) (chosenPresIsColimit G) θ.hom θ'.hom

/-- Canonical comparison isomorphism `(modExtend Φ).obj F ≅ cokernel (Φ.map f)` associated to an
arbitrary representable presentation `hc` of `F` in `mod C` (without assuming binary biproducts in
`C`). -/
noncomputable def modExtendPresentationIso (Φ : C ⥤ D) [Φ.Additive]
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    (modExtend Φ).obj F ≅ cokernel (Φ.map f) where
  hom := presentationMap Φ (chosenPres_w F) (isColimitPreadditiveYonedaOfModYoneda hc) (𝟙 F.obj)
  inv := presentationMap Φ (modYoneda_w_hom w) (chosenPresIsColimit F) (𝟙 F.obj)
  hom_inv_id := by
    dsimp [modExtend]
    rw [← presentationMap_comp Φ, Category.id_comp, presentationMap_id Φ (chosenPresIsColimit F)]
  inv_hom_id := by
    dsimp [modExtend]
    rw [← presentationMap_comp Φ, Category.id_comp,
      presentationMap_id Φ (isColimitPreadditiveYonedaOfModYoneda hc)]

/-- Commutativity of `modExtendPresentationIso` with any lift `β : Y₁ ⟶ Y₂` of a morphism
`θ : F ⟶ G` between two representable presentations in `mod C`. -/
@[reassoc]
theorem cokernel_π_modExtendPresentationIso_inv_map_hom (Φ : C ⥤ D) [Φ.Additive]
    {F G : (isFinitelyPresentedFunctor C).FullSubcategory}
    {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {p₁ : modYoneda.obj Y₁ ⟶ F} {w₁ : modYoneda.map f₁ ≫ p₁ = 0}
    (hc₁ : IsColimit (CokernelCofork.ofπ p₁ w₁))
    {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {p₂ : modYoneda.obj Y₂ ⟶ G} {w₂ : modYoneda.map f₂ ≫ p₂ = 0}
    (hc₂ : IsColimit (CokernelCofork.ofπ p₂ w₂))
    {θ : F ⟶ G} {β : Y₁ ⟶ Y₂} (hβ : modYoneda.map β ≫ p₂ = p₁ ≫ θ) :
    cokernel.π (Φ.map f₁) ≫ (modExtendPresentationIso Φ hc₁).inv ≫
        (modExtend Φ).map θ ≫ (modExtendPresentationIso Φ hc₂).hom =
      Φ.map β ≫ cokernel.π (Φ.map f₂) := by
  have hcomp : (modExtendPresentationIso Φ hc₁).inv ≫
      (modExtend Φ).map θ ≫ (modExtendPresentationIso Φ hc₂).hom =
      presentationMap Φ (modYoneda_w_hom w₁) (isColimitPreadditiveYonedaOfModYoneda hc₂) θ.hom := by
    dsimp [modExtend, modExtendPresentationIso]
    rw [← presentationMap_comp Φ, ← presentationMap_comp Φ, Category.id_comp, Category.comp_id]
  rw [hcomp, cokernel_π_presentationMap Φ (modYoneda_w_hom w₁)
    (isColimitPreadditiveYonedaOfModYoneda hc₂)
    (by simpa using (isFinitelyPresentedFunctor C).ι.congr_map hβ)]

private noncomputable def cokernelMapZeroIso {X Y : C} (Φ : C ⥤ D) [Φ.Additive] :
    cokernel (Φ.map (0 : X ⟶ Y)) ≅ Φ.obj Y where
  hom := cokernel.desc (Φ.map (0 : X ⟶ Y)) (𝟙 (Φ.obj Y)) (by simp)
  inv := cokernel.π (Φ.map (0 : X ⟶ Y))
  hom_inv_id := coequalizer.hom_ext (by simp)
  inv_hom_id := cokernel.π_desc _ _ _

private def modYonedaIdIsColimit (Y : C) :
    IsColimit (CokernelCofork.ofπ (f := modYoneda.map (0 : Y ⟶ Y))
      (𝟙 (modYoneda.obj Y)) (by simp)) :=
  CokernelCofork.IsColimit.ofId _ (Functor.map_zero _ _ _)

/-- Canonical natural isomorphism `modYoneda ⋙ modExtend Φ ≅ Φ` identifying the cokernel
extension on representable functors with `Φ`. -/
noncomputable def modYonedaCompModExtendIso (Φ : C ⥤ D) [Φ.Additive] :
    modYoneda ⋙ modExtend Φ ≅ Φ :=
  NatIso.ofComponents
    (fun Y ↦ modExtendPresentationIso Φ (modYonedaIdIsColimit Y) ≪≫ cokernelMapZeroIso Φ)
    (fun {X Y} f ↦ by
      rw [← cancel_epi (modExtendPresentationIso Φ (modYonedaIdIsColimit X)).inv,
        ← cancel_epi (cokernel.π (Φ.map (0 : X ⟶ X)))]
      have h1 : cokernel.π (Φ.map (0 : X ⟶ X)) ≫ (cokernelMapZeroIso Φ).hom = 𝟙 (Φ.obj X) :=
        cokernel.π_desc _ _ _
      have h2 : cokernel.π (Φ.map (0 : Y ⟶ Y)) ≫ (cokernelMapZeroIso Φ).hom = 𝟙 (Φ.obj Y) :=
        cokernel.π_desc _ _ _
      refine (cokernel_π_modExtendPresentationIso_inv_map_hom_assoc Φ
        (modYonedaIdIsColimit X) (modYonedaIdIsColimit Y)
        (θ := modYoneda.map f) (β := f) (by simp) (cokernelMapZeroIso Φ).hom).trans ?_
      dsimp [Iso.trans]
      rw [h2, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc]
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ Φ.map f) h1.symm).trans
        (Category.assoc _ _ _)))

/-- Compatibility of `modYonedaCompModExtendIso` with the cokernel projection of any presentation
`hc` of `F` in `mod C`. -/
@[reassoc]
theorem modYonedaCompModExtendIso_inv_app_comp_map_hom (Φ : C ⥤ D) [Φ.Additive]
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    (modYonedaCompModExtendIso Φ).inv.app Y ≫ (modExtend Φ).map p ≫
      (modExtendPresentationIso Φ hc).hom = cokernel.π (Φ.map f) := by
  change (cokernel.π (Φ.map (0 : Y ⟶ Y)) ≫
      (modExtendPresentationIso Φ (modYonedaIdIsColimit Y)).inv) ≫
      (modExtend Φ).map p ≫ (modExtendPresentationIso Φ hc).hom = cokernel.π (Φ.map f)
  rw [Category.assoc, cokernel_π_modExtendPresentationIso_inv_map_hom Φ (modYonedaIdIsColimit Y) hc
    (θ := p) (β := 𝟙 Y) (by rw [modYoneda.map_id]), Φ.map_id, Category.id_comp]

/-- Inverse presentation comparison composed with `cokernel.π (Φ.map f)`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_modExtendPresentationIso_inv (Φ : C ⥤ D) [Φ.Additive]
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    cokernel.π (Φ.map f) ≫ (modExtendPresentationIso Φ hc).inv =
      (modYonedaCompModExtendIso Φ).inv.app Y ≫ (modExtend Φ).map p := by
  rw [← modYonedaCompModExtendIso_inv_app_comp_map_hom Φ hc, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Forward presentation comparison composed with `(modExtend Φ).map p`. -/
@[reassoc (attr := simp)]
lemma modExtend_map_comp_modExtendPresentationIso_hom (Φ : C ⥤ D) [Φ.Additive]
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    (modExtend Φ).map p ≫ (modExtendPresentationIso Φ hc).hom =
      (modYonedaCompModExtendIso Φ).hom.app Y ≫ cokernel.π (Φ.map f) := by
  rw [← cancel_epi ((modYonedaCompModExtendIso Φ).inv.app Y),
    modYonedaCompModExtendIso_inv_app_comp_map_hom, Iso.inv_hom_id_app_assoc]

/-- Cofork condition in `D` induced by applying `modExtend Φ` to any presentation `w` in `mod C`. -/
lemma modExtend_presentation_w (Φ : C ⥤ D) [Φ.Additive]
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} (w : modYoneda.map f ≫ p = 0) :
    Φ.map f ≫ (modYonedaCompModExtendIso Φ).inv.app Y ≫ (modExtend Φ).map p = 0 := by
  rw [reassoc_of% ((modYonedaCompModExtendIso Φ).inv.naturality f), ← (modExtend Φ).map_comp, w,
    (modExtend Φ).map_zero, comp_zero]

/-- For **every** representable presentation `hc` of `F` in `mod C`, `(modExtend Φ).obj F` is a
cokernel of `Φ.map f` in `D` via `(modYonedaCompModExtendIso Φ).inv.app Y ≫ (modExtend Φ).map p`.
This holds without assuming binary biproducts in `C`. -/
noncomputable def isColimitModExtendOfPresentation (Φ : C ⥤ D) [Φ.Additive]
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    IsColimit (CokernelCofork.ofπ
      ((modYonedaCompModExtendIso Φ).inv.app Y ≫ (modExtend Φ).map p)
      (modExtend_presentation_w Φ w)) :=
  IsColimit.ofIsoColimit (cokernelIsCokernel (Φ.map f))
    (Cofork.ext (modExtendPresentationIso Φ hc).symm
      (cokernel_π_modExtendPresentationIso_inv Φ hc))

/-- Every `modExtend Φ` preserves cokernels of morphisms in the image of `modYoneda`, even without
assuming binary biproducts in `C`. -/
instance preservesColimit_modYoneda_map_modExtend (Φ : C ⥤ D) [Φ.Additive]
    {X Y : C} (f : X ⟶ Y) :
    PreservesColimit (parallelPair (modYoneda.map f) 0) (modExtend Φ) := by
  let pCf : modYoneda.obj Y ⟶ modCokernelObj f :=
    ObjectProperty.homMk (cokernel.π (preadditiveYoneda.map f))
  have hwCf : modYoneda.map f ≫ pCf = 0 := ObjectProperty.hom_ext _ (cokernel.condition _)
  let hcCf : IsColimit (CokernelCofork.ofπ pCf hwCf) := modCokernelIsColimit f
  refine preservesColimit_of_preserves_colimit_cocone hcCf ?_
  apply (CokernelCofork.isColimitMapCoconeEquiv _ (modExtend Φ)).2
  let hD := isColimitModExtendOfPresentation Φ hcCf
  have : Epi ((modExtend Φ).map pCf) := by
    have : Epi ((modYonedaCompModExtendIso Φ).inv.app Y ≫ (modExtend Φ).map pCf) :=
      Cofork.IsColimit.epi hD
    exact epi_of_epi ((modYonedaCompModExtendIso Φ).inv.app Y) ((modExtend Φ).map pCf)
  have : Epi ((modExtend Φ).map (CokernelCofork.ofπ pCf hwCf).π) := ‹Epi ((modExtend Φ).map pCf)›
  refine CokernelCofork.IsColimit.ofπ' _
    (by rw [← (modExtend Φ).map_comp, Cofork.π_ofπ, hwCf, (modExtend Φ).map_zero]) fun t ht ↦ ?_
  obtain ⟨u, hu⟩ := CokernelCofork.IsColimit.desc' hD
    ((modYonedaCompModExtendIso Φ).inv.app Y ≫ t)
    (by rw [reassoc_of% ((modYonedaCompModExtendIso Φ).inv.naturality f), ht, comp_zero])
  rw [Cofork.π_ofπ] at hu
  exact ⟨u, (cancel_epi ((modYonedaCompModExtendIso Φ).inv.app Y)).1 (by rwa [← Category.assoc])⟩

/-- Functorial extension `modExtend Φ ⟶ modExtend Φ'` of a natural transformation `τ : Φ ⟶ Φ'`
between additive functors. -/
noncomputable def modExtendNatTrans {Φ Φ' : C ⥤ D} [Φ.Additive] [Φ'.Additive] (τ : Φ ⟶ Φ') :
    modExtend Φ ⟶ modExtend Φ' :=
  descModYonedaNatTrans (fun _ _ _ ↦ inferInstance)
    ((modYonedaCompModExtendIso Φ).hom ≫ τ ≫ (modYonedaCompModExtendIso Φ').inv)

/-- Precomposing `modExtendNatTrans τ` with `modYoneda` conjugates `τ` by
`modYonedaCompModExtendIso`. -/
@[simp]
lemma whiskerLeft_modYoneda_modExtendNatTrans {Φ Φ' : C ⥤ D} [Φ.Additive] [Φ'.Additive]
    (τ : Φ ⟶ Φ') :
    Functor.whiskerLeft modYoneda (modExtendNatTrans τ) =
      (modYonedaCompModExtendIso Φ).hom ≫ τ ≫ (modYonedaCompModExtendIso Φ').inv :=
  whiskerLeft_modYoneda_descModYonedaNatTrans _ _

/-- Compatibility of `(modExtendNatTrans τ).app (modYoneda.obj Y)` with
`(modYonedaCompModExtendIso _).hom.app Y`. -/
@[reassoc (attr := simp)]
lemma modExtendNatTrans_app_modYoneda_comp_hom {Φ Φ' : C ⥤ D} [Φ.Additive] [Φ'.Additive]
    (τ : Φ ⟶ Φ') (Y : C) :
    (modExtendNatTrans τ).app (modYoneda.obj Y) ≫ (modYonedaCompModExtendIso Φ').hom.app Y =
      (modYonedaCompModExtendIso Φ).hom.app Y ≫ τ.app Y := by
  have h := congrArg (fun η ↦ η.app Y) (whiskerLeft_modYoneda_modExtendNatTrans τ)
  dsimp at h
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Compatibility of `(modYonedaCompModExtendIso Φ).inv.app Y` with
`(modExtendNatTrans τ).app (modYoneda.obj Y)`. -/
@[reassoc (attr := simp)]
lemma modYonedaCompModExtendIso_inv_comp_modExtendNatTrans_app {Φ Φ' : C ⥤ D}
    [Φ.Additive] [Φ'.Additive] (τ : Φ ⟶ Φ') (Y : C) :
    (modYonedaCompModExtendIso Φ).inv.app Y ≫ (modExtendNatTrans τ).app (modYoneda.obj Y) =
      τ.app Y ≫ (modYonedaCompModExtendIso Φ').inv.app Y := by
  have h := congrArg (fun η ↦ η.app Y) (whiskerLeft_modYoneda_modExtendNatTrans τ)
  dsimp at h
  rw [h, Iso.inv_hom_id_app_assoc]

/-- Presentation-level formula for `modExtendNatTrans τ` on any representable presentation `hc`
of `F` in `mod C`. -/
@[reassoc]
theorem cokernel_π_modExtendPresentationIso_inv_natTrans_hom {Φ Φ' : C ⥤ D}
    [Φ.Additive] [Φ'.Additive] (τ : Φ ⟶ Φ')
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    cokernel.π (Φ.map f) ≫ (modExtendPresentationIso Φ hc).inv ≫
        (modExtendNatTrans τ).app F ≫ (modExtendPresentationIso Φ' hc).hom =
      τ.app Y ≫ cokernel.π (Φ'.map f) := by
  simp

/-- `modExtendNatTrans` sends the identity natural transformation to the identity. -/
@[simp]
lemma modExtendNatTrans_id (Φ : C ⥤ D) [Φ.Additive] :
    modExtendNatTrans (𝟙 Φ) = 𝟙 (modExtend Φ) :=
  (modExtend_natTrans_ext (fun _ _ _ ↦ inferInstance)).2 (by simp)

/-- `modExtendNatTrans` preserves vertical composition of natural transformations. -/
@[simp]
lemma modExtendNatTrans_comp {Φ₁ Φ₂ Φ₃ : C ⥤ D} [Φ₁.Additive] [Φ₂.Additive] [Φ₃.Additive]
    (τ₁ : Φ₁ ⟶ Φ₂) (τ₂ : Φ₂ ⟶ Φ₃) :
    modExtendNatTrans (τ₁ ≫ τ₂) = modExtendNatTrans τ₁ ≫ modExtendNatTrans τ₂ :=
  (modExtend_natTrans_ext (fun _ _ _ ↦ inferInstance)).2 (by ext Y; simp)

/-- `modExtendNatTrans` preserves the zero natural transformation. -/
@[simp]
lemma modExtendNatTrans_zero (Φ Φ' : C ⥤ D) [Φ.Additive] [Φ'.Additive] :
    modExtendNatTrans (0 : Φ ⟶ Φ') = 0 :=
  (modExtend_natTrans_ext (fun _ _ _ ↦ inferInstance)).2 (by ext Y; simp)

/-- `modExtendNatTrans` is additive on natural transformations. -/
@[simp]
lemma modExtendNatTrans_add {Φ Φ' : C ⥤ D} [Φ.Additive] [Φ'.Additive] (τ₁ τ₂ : Φ ⟶ Φ') :
    modExtendNatTrans (τ₁ + τ₂) = modExtendNatTrans τ₁ + modExtendNatTrans τ₂ := by
  apply (modExtend_natTrans_ext (fun _ _ _ ↦ inferInstance)).2
  ext Y
  rw [← cancel_mono ((modYonedaCompModExtendIso Φ').hom.app Y)]
  change (modExtendNatTrans (τ₁ + τ₂)).app (modYoneda.obj Y) ≫
      (modYonedaCompModExtendIso Φ').hom.app Y =
    ((modExtendNatTrans τ₁).app (modYoneda.obj Y) +
      (modExtendNatTrans τ₂).app (modYoneda.obj Y)) ≫
      (modYonedaCompModExtendIso Φ').hom.app Y
  simp [Preadditive.add_comp, Preadditive.comp_add]

private noncomputable def modExtendCompModYonedaAppIso
    (Ψ : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D) [Ψ.Additive]
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ]
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    (modExtend (modYoneda ⋙ Ψ)).obj F ≅ Ψ.obj F :=
  (isColimitModExtendOfPresentation (modYoneda ⋙ Ψ)
    (chosenModIsColimit F)).coconePointUniqueUpToIso
    (CokernelCofork.mapIsColimit _ (chosenModIsColimit F) Ψ)

private lemma map_chosenPresProj_modExtendCompModYonedaAppIso_hom
    (Ψ : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D) [Ψ.Additive]
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ]
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
        (modExtend (modYoneda ⋙ Ψ)).map
          (ObjectProperty.homMk (chosenPresProj F) : modYoneda.obj (chosenPresY F) ⟶ F)) ≫
      (modExtendCompModYonedaAppIso Ψ F).hom =
      Ψ.map (ObjectProperty.homMk (chosenPresProj F) : modYoneda.obj (chosenPresY F) ⟶ F) :=
  (isColimitModExtendOfPresentation (modYoneda ⋙ Ψ)
    (chosenModIsColimit F)).comp_coconePointUniqueUpToIso_hom
    (CokernelCofork.mapIsColimit _ (chosenModIsColimit F) Ψ) WalkingParallelPair.one

/-- Canonical natural isomorphism `modExtend (modYoneda ⋙ Ψ) ≅ Ψ` for any additive functor
`Ψ : mod C ⥤ D` that preserves cokernels of morphisms in the image of `modYoneda`. -/
noncomputable def modExtendCompModYonedaIso
    (Ψ : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D) [Ψ.Additive]
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ] :
    modExtend (modYoneda ⋙ Ψ) ≅ Ψ :=
  NatIso.ofComponents (modExtendCompModYonedaAppIso Ψ)
    (fun {F G} θ ↦ by
      let pF : modYoneda.obj (chosenPresY F) ⟶ F := ObjectProperty.homMk (chosenPresProj F)
      let pG : modYoneda.obj (chosenPresY G) ⟶ G := ObjectProperty.homMk (chosenPresProj G)
      have : Epi ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
          (modExtend (modYoneda ⋙ Ψ)).map pF) :=
        Cofork.IsColimit.epi
          (isColimitModExtendOfPresentation (modYoneda ⋙ Ψ) (chosenModIsColimit F))
      obtain ⟨β, hβ⟩ := exists_preadditiveYoneda_map_comp_eq (chosenPresProj G)
        (chosenPresProj F ≫ θ.hom)
      have hβ_mod : modYoneda.map β ≫ pG = pF ≫ θ := ObjectProperty.hom_ext _ hβ
      have hF : ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
          (modExtend (modYoneda ⋙ Ψ)).map pF) ≫ (modExtendCompModYonedaAppIso Ψ F).hom =
          Ψ.map pF := map_chosenPresProj_modExtendCompModYonedaAppIso_hom Ψ F
      have hG : ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY G) ≫
          (modExtend (modYoneda ⋙ Ψ)).map pG) ≫ (modExtendCompModYonedaAppIso Ψ G).hom =
          Ψ.map pG := map_chosenPresProj_modExtendCompModYonedaAppIso_hom Ψ G
      have hnat : Ψ.map (modYoneda.map β) ≫
          (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY G) =
          (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
            (modExtend (modYoneda ⋙ Ψ)).map (modYoneda.map β) :=
        (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.naturality β
      have h1 : (modExtend (modYoneda ⋙ Ψ)).map pF ≫ (modExtend (modYoneda ⋙ Ψ)).map θ =
          (modExtend (modYoneda ⋙ Ψ)).map (modYoneda.map β) ≫
            (modExtend (modYoneda ⋙ Ψ)).map pG := by
        rw [← Functor.map_comp, ← Functor.map_comp, hβ_mod]
      rw [← cancel_epi ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
        (modExtend (modYoneda ⋙ Ψ)).map pF)]
      calc
        ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
            (modExtend (modYoneda ⋙ Ψ)).map pF) ≫
            ((modExtend (modYoneda ⋙ Ψ)).map θ ≫ (modExtendCompModYonedaAppIso Ψ G).hom)
            = ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
                (modExtend (modYoneda ⋙ Ψ)).map (modYoneda.map β)) ≫
                (modExtend (modYoneda ⋙ Ψ)).map pG ≫
                (modExtendCompModYonedaAppIso Ψ G).hom := by
              simp only [Category.assoc, reassoc_of% h1]
        _ = Ψ.map (modYoneda.map β) ≫
              (((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY G) ≫
              (modExtend (modYoneda ⋙ Ψ)).map pG) ≫
              (modExtendCompModYonedaAppIso Ψ G).hom) := by
              rw [← hnat]; simp only [Category.assoc]
        _ = ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
              (modExtend (modYoneda ⋙ Ψ)).map pF) ≫
              ((modExtendCompModYonedaAppIso Ψ F).hom ≫ Ψ.map θ) := by
              rw [hG, ← Ψ.map_comp, hβ_mod, Ψ.map_comp, ← hF, Category.assoc])

/-- Whiskering `(modExtendCompModYonedaIso Ψ).hom` on the left by `modYoneda` recovers
`(modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).hom`. -/
@[simp]
lemma whiskerLeft_modYoneda_modExtendCompModYonedaIso_hom
    (Ψ : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D) [Ψ.Additive]
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ] :
    Functor.whiskerLeft modYoneda (modExtendCompModYonedaIso Ψ).hom =
      (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).hom := by
  ext Y
  let F := modYoneda.obj Y
  let pF : modYoneda.obj (chosenPresY F) ⟶ F := ObjectProperty.homMk (chosenPresProj F)
  have : Epi ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
      (modExtend (modYoneda ⋙ Ψ)).map pF) :=
    Cofork.IsColimit.epi (isColimitModExtendOfPresentation (modYoneda ⋙ Ψ) (chosenModIsColimit F))
  obtain ⟨u, hu⟩ := modYoneda.map_surjective pF
  rw [← cancel_epi ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
    (modExtend (modYoneda ⋙ Ψ)).map pF)]
  change ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
      (modExtend (modYoneda ⋙ Ψ)).map pF) ≫ (modExtendCompModYonedaAppIso Ψ F).hom =
    ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
      (modExtend (modYoneda ⋙ Ψ)).map pF) ≫
      (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).hom.app Y
  have hF : ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app (chosenPresY F) ≫
      (modExtend (modYoneda ⋙ Ψ)).map pF) ≫ (modExtendCompModYonedaAppIso Ψ F).hom =
      Ψ.map pF := map_chosenPresProj_modExtendCompModYonedaAppIso_hom Ψ F
  have hnat : (modExtend (modYoneda ⋙ Ψ)).map (modYoneda.map u) ≫
      (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).hom.app Y =
      (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).hom.app (chosenPresY F) ≫
        Ψ.map (modYoneda.map u) := (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).hom.naturality u
  rw [hF, ← hu, Category.assoc, hnat, Iso.inv_hom_id_app_assoc]

/-- Whiskering `(modExtendCompModYonedaIso Ψ).inv` on the left by `modYoneda` recovers
`(modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv`. -/
@[simp]
lemma whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv
    (Ψ : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ D) [Ψ.Additive]
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair (modYoneda.map f) 0) Ψ] :
    Functor.whiskerLeft modYoneda (modExtendCompModYonedaIso Ψ).inv =
      (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv := by
  ext Y
  rw [← cancel_epi ((modExtendCompModYonedaIso Ψ).hom.app (modYoneda.obj Y))]
  change (modExtendCompModYonedaIso Ψ).hom.app (modYoneda.obj Y) ≫
      (modExtendCompModYonedaIso Ψ).inv.app (modYoneda.obj Y) =
    (modExtendCompModYonedaIso Ψ).hom.app (modYoneda.obj Y) ≫
      (modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).inv.app Y
  have h := congrArg (fun η ↦ η.app Y) (whiskerLeft_modYoneda_modExtendCompModYonedaIso_hom Ψ)
  dsimp at h
  rw [Iso.hom_inv_id_app, h]
  exact ((modYonedaCompModExtendIso (modYoneda ⋙ Ψ)).hom_inv_id_app Y).symm

end HasCokernels

end PresentationsAndExtension

end TauCeti
