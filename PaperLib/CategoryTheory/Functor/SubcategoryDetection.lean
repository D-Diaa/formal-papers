module

public import PaperLib.CategoryTheory.Functor.SubcategoryProfiniteQuotient

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Factored Monomorphism Detection and Replete Closure on Subcategory Presheaf Quotients

Building on `PaperLib.CategoryTheory.Functor.SubcategoryQuotient` and
`PaperLib.CategoryTheory.Functor.SubcategoryProfiniteQuotient`, this module establishes factored
monomorphism and isomorphism detection without requiring target separatedness (`List.TFAE` criteria
in both `Cᵒᵖ ⥤ Type w` and `Cᵒᵖ ⥤ Profinite.{w}`), arbitrary-functor object-image agreement via
`CategoryTheory.functorObjProp`, replete `CategoryTheory.ObjectProperty.isoClosure` invariance,
profinite idempotence and universal hom-set equivalences, and explicit binary-product isomorphisms
for $\beta_{\mathcal{D}}$ and $\beta_{\mathcal{D}}^{\mathrm{prof}}$.

## Main declarations

- `CategoryTheory.mono_of_comp_toSubcategoryPresheafQuotient_iff_injective`,
  `CategoryTheory.mono_of_comp_toSubcategoryPresheafQuotient_iff_mono_whiskerLeft`,
  `CategoryTheory.mono_of_comp_toSubcategoryPresheafQuotient_tfae`,
  `CategoryTheory.isIso_of_comp_toSubcategoryPresheafQuotient_iff`:
  monomorphism and isomorphism detection for arbitrary factored morphisms
  $\nu_{\mathcal{D}} : \beta_{\mathcal{D}} F \to G$ in `Cᵒᵖ ⥤ Type w`.
- `CategoryTheory.functorObjProp`, `CategoryTheory.subcategoryDetectSetoid_functorObjProp_iff`,
  `CategoryTheory.functorObjProp_fullSubcategory_ι`,
  `CategoryTheory.subcategoryDetectSetoid_isoClosure_iff`,
  `CategoryTheory.isIso_subcategoryPresheafQuotientOfLE_of_le_isoClosure`,
  `CategoryTheory.subcategoryPresheafQuotientIsoClosureIso`,
  `CategoryTheory.subcategoryPresheafQuotientProdIso`:
  strict functor object image, full-subcategory generation, `isoClosure` invariance, and binary
  product isomorphism on `Cᵒᵖ ⥤ Type w`.
- `CategoryTheory.mono_profinite_of_comp_toSubcategoryQuotient_iff_injective`,
  `CategoryTheory.mono_profinite_of_comp_toSubcategoryQuotient_iff_mono_whiskerLeft`,
  `CategoryTheory.mono_profinite_of_comp_toSubcategoryQuotient_tfae`,
  `CategoryTheory.isIso_profinite_of_comp_toSubcategoryQuotient_iff`:
  profinite factored monomorphism and isomorphism detection via `forget Profinite`.
- `CategoryTheory.subcategoryProfinitePresheafQuotientIdempotentIso`,
  `CategoryTheory.existsUnique_subcategoryProfinitePresheafQuotient_factorization`,
  `CategoryTheory.subcategoryProfinitePresheafQuotientHomEquiv`,
  `CategoryTheory.isIso_subcategoryProfinitePresheafQuotientOfLE_of_le_isoClosure`,
  `CategoryTheory.subcategoryProfinitePresheafQuotientIsoClosureIso`,
  `CategoryTheory.subcategoryProfinitePresheafQuotientProdIso`:
  profinite idempotence, universal hom-set bijection, `isoClosure` invariance, and binary product
  isomorphism on `Cᵒᵖ ⥤ Profinite.{w}`.
-/

@[expose] public section

section SetFactoredMonomorphismDetection

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Let `ν : F ⟶ G` be any morphism in `Cᵒᵖ ⥤ Type w` factoring across
`(toSubcategoryPresheafQuotient D).app F` as `νD : (subcategoryPresheafQuotient D).obj F ⟶ G`
(without assuming `G` is `D`-separated). Then `νD` is a monomorphism if and only if `ν.app (op Y)`
is injective for every `Y : C` satisfying `D Y`. -/
theorem mono_of_comp_toSubcategoryPresheafQuotient_iff_injective {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Type w} {ν : F ⟶ G} {νD : (subcategoryPresheafQuotient D).obj F ⟶ G}
    (hfac : (toSubcategoryPresheafQuotient D).app F ≫ νD = ν) :
    Mono νD ↔ ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  rw [NatTrans.mono_iff_mono_app]
  simp only [mono_iff_injective]
  refine ⟨fun hmono Y hY x y hxy ↦ ?_, fun hinj X q₁ q₂ hxy ↦ ?_⟩
  · apply (bijective_toSubcategoryPresheafQuotient_app_app_of_prop F hY).1
    apply hmono (op Y)
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op Y)) x
    have hy := ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op Y)) y
    exact hx.trans (hxy.trans hy.symm)
  · rcases X with ⟨X⟩
    obtain ⟨x, rfl⟩ := surjective_toSubcategoryPresheafQuotient_app_app D F (op X) q₁
    obtain ⟨y, rfl⟩ := surjective_toSubcategoryPresheafQuotient_app_app D F (op X) q₂
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op X)) x
    have hy := ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op X)) y
    have hνX : ν.app (op X) x = ν.app (op X) y := hx.symm.trans (hxy.trans hy)
    refine isSubcategorySeparated_subcategoryPresheafQuotient_obj D F X _ _ fun Y hY u ↦ ?_
    let πF := (toSubcategoryPresheafQuotient D).app F
    have hπx := ConcreteCategory.congr_hom (πF.naturality u.op) x
    have hπy := ConcreteCategory.congr_hom (πF.naturality u.op) y
    have hfx : F.map u.op x = F.map u.op y := by
      apply hinj hY
      have hnatx := ConcreteCategory.congr_hom (ν.naturality u.op) x
      have hnaty := ConcreteCategory.congr_hom (ν.naturality u.op) y
      exact hnatx.trans ((congrArg (G.map u.op) hνX).trans hnaty.symm)
    exact hπx.symm.trans ((congrArg (πF.app (op Y)) hfx).trans hπy)

/-- If `ν : F ⟶ G` in `Cᵒᵖ ⥤ Type w` factors across `(toSubcategoryPresheafQuotient D).app F` as
`νD : (subcategoryPresheafQuotient D).obj F ⟶ G`, then `νD` is a monomorphism if and only if the
restriction `Functor.whiskerLeft D.ι.op ν` is a monomorphism in `D.FullSubcategoryᵒᵖ ⥤ Type w`. -/
theorem mono_of_comp_toSubcategoryPresheafQuotient_iff_mono_whiskerLeft {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Type w} {ν : F ⟶ G} {νD : (subcategoryPresheafQuotient D).obj F ⟶ G}
    (hfac : (toSubcategoryPresheafQuotient D).app F ≫ νD = ν) :
    Mono νD ↔ Mono (Functor.whiskerLeft D.ι.op ν) := by
  rw [mono_of_comp_toSubcategoryPresheafQuotient_iff_injective hfac,
    ← mono_subcategoryPresheafQuotient_map_iff,
    mono_subcategoryPresheafQuotient_map_iff_mono_whiskerLeft]

/-- Five-way equivalence characterizing monomorphic factored morphisms
`νD : (subcategoryPresheafQuotient D).obj F ⟶ G` on set-valued presheaves. -/
theorem mono_of_comp_toSubcategoryPresheafQuotient_tfae {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Type w} {ν : F ⟶ G} {νD : (subcategoryPresheafQuotient D).obj F ⟶ G}
    (hfac : (toSubcategoryPresheafQuotient D).app F ≫ νD = ν) :
    List.TFAE [Mono νD,
      ∀ X : Cᵒᵖ, Function.Injective (νD.app X),
      Mono (Functor.whiskerLeft D.ι.op ν),
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)),
      Mono ((subcategoryPresheafQuotient D).map ν)] := by
  tfae_have 1 ↔ 4 := mono_of_comp_toSubcategoryPresheafQuotient_iff_injective hfac
  tfae_have 1 ↔ 2 := by
    rw [NatTrans.mono_iff_mono_app]
    simp only [mono_iff_injective]
  tfae_have 3 ↔ 4 := by
    rw [← mono_subcategoryPresheafQuotient_map_iff_mono_whiskerLeft,
      mono_subcategoryPresheafQuotient_map_iff]
  tfae_have 5 ↔ 4 := mono_subcategoryPresheafQuotient_map_iff D ν
  tfae_finish

/-- When `ν : F ⟶ G` is an epimorphism in `Cᵒᵖ ⥤ Type w` factoring across
`(toSubcategoryPresheafQuotient D).app F` as `νD`, `νD` is an isomorphism if and only if
`ν.app (op Y)` is injective for every `Y : C` satisfying `D Y`. -/
theorem isIso_of_comp_toSubcategoryPresheafQuotient_iff {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Type w} {ν : F ⟶ G} [Epi ν] {νD : (subcategoryPresheafQuotient D).obj F ⟶ G}
    (hfac : (toSubcategoryPresheafQuotient D).app F ≫ νD = ν) :
    IsIso νD ↔ ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  have hcomp_epi : Epi ((toSubcategoryPresheafQuotient D).app F ≫ νD) := by rwa [hfac]
  have hepi : Epi νD := epi_of_epi ((toSubcategoryPresheafQuotient D).app F) νD
  rw [← mono_of_comp_toSubcategoryPresheafQuotient_iff_injective hfac]
  refine ⟨fun _ ↦ inferInstance, fun hmono ↦ ?_⟩
  have : ∀ X : Cᵒᵖ, IsIso (νD.app X) := fun X ↦
    (isIso_iff_bijective _).mpr ⟨(mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app νD).mp
      hmono X), (epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app νD).mp hepi X)⟩
  exact NatIso.isIso_of_isIso_app νD

end CategoryTheory

end SetFactoredMonomorphismDetection

section FunctorImageRepleteClosureAndProducts

open CategoryTheory Limits Opposite

universe w v' u' v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Object property on a category `C` selecting the objects in the strict image of a functor
`J : DSub ⥤ C` (such as a wide or non-full subcategory inclusion). -/
def functorObjProp {DSub : Type u'} [Category.{v'} DSub] (J : DSub ⥤ C) : ObjectProperty C :=
  fun Y ↦ ∃ d : DSub, J.obj d = Y

/-- Definitional unfolding of `functorObjProp`. -/
lemma functorObjProp_def {DSub : Type u'} [Category.{v'} DSub] (J : DSub ⥤ C) :
    functorObjProp J = fun Y ↦ ∃ d : DSub, J.obj d = Y := rfl

/-- Membership equivalence for `functorObjProp J`. -/
@[grind =]
lemma functorObjProp_iff {DSub : Type u'} [Category.{v'} DSub] (J : DSub ⥤ C) (Y : C) :
    functorObjProp J Y ↔ ∃ d : DSub, J.obj d = Y := Iff.rfl

/-- Concrete positive `[Nontrivial]` witness on `Discrete Bool`: the constant functor at
`Discrete.mk false` selects `Discrete.mk false` in `CategoryTheory.functorObjProp`. -/
theorem functorObjProp_const_false :
    functorObjProp ((Functor.const (Discrete Bool)).obj (Discrete.mk false))
      (Discrete.mk false) :=
  ⟨Discrete.mk false, rfl⟩

/-- Concrete negative `[Nontrivial]` witness on `Discrete Bool`: the constant functor at
`Discrete.mk false` omits `Discrete.mk true` in `CategoryTheory.functorObjProp`. -/
theorem not_functorObjProp_const_false_true :
    ¬ functorObjProp ((Functor.const (Discrete Bool)).obj (Discrete.mk false))
      (Discrete.mk true) := by
  rintro ⟨_, h⟩
  cases h

/-- Positive `[Nontrivial]` witness for `CategoryTheory.functorObjProp` on `Discrete Bool`. -/
theorem exists_nontrivial_functorObjProp :
    ∃ (X : Type) (_hX : Nontrivial X) (inst : Category.{0} X) (J : X ⥤ X) (x : X),
      @functorObjProp X inst X inst J x :=
  ⟨Discrete Bool, ⟨⟨Discrete.mk true, Discrete.mk false, by decide⟩⟩, inferInstance,
    (Functor.const (Discrete Bool)).obj (Discrete.mk false), Discrete.mk false,
    functorObjProp_const_false⟩

/-- Negative `[Nontrivial]` non-tautology witness for `CategoryTheory.functorObjProp` on
`Discrete Bool`. -/
theorem exists_nontrivial_not_functorObjProp :
    ∃ (X : Type) (_hX : Nontrivial X) (inst : Category.{0} X) (J : X ⥤ X) (x : X),
      ¬ @functorObjProp X inst X inst J x :=
  ⟨Discrete Bool, ⟨⟨Discrete.mk true, Discrete.mk false, by decide⟩⟩, inferInstance,
    (Functor.const (Discrete Bool)).obj (Discrete.mk false), Discrete.mk true,
    not_functorObjProp_const_false_true⟩

/-- For any subcategory inclusion or functor `J : DSub ⥤ C`, two sections `x, y ∈ F(X)` are
equivalent under `subcategoryDetectSetoid (functorObjProp J)` if and only if `F(j)(x) = F(j)(y)`
for every object `d : DSub` and morphism `j : J.obj d ⟶ X` in `C`. -/
theorem subcategoryDetectSetoid_functorObjProp_iff {DSub : Type u'} [Category.{v'} DSub]
    (J : DSub ⥤ C) (F : Cᵒᵖ ⥤ Type w) (X : C) (x y : F.obj (op X)) :
    (subcategoryDetectSetoid (functorObjProp J) F X).r x y ↔
      ∀ (d : DSub) (j : J.obj d ⟶ X), F.map j.op x = F.map j.op y := by
  rw [subcategoryDetectSetoid_rel_iff]
  refine ⟨fun h d j ↦ @h (J.obj d) ((functorObjProp_iff J (J.obj d)).mpr ⟨d, rfl⟩) j,
    fun h Y hY j ↦ ?_⟩
  rcases (functorObjProp_iff J Y).mp hY with ⟨d, rfl⟩
  exact h d j

/-- The object property of the full subcategory generated by `J : DSub ⥤ C` coincides with
`functorObjProp J`, showing that `CategoryTheory.subcategoryPresheafQuotient` depends only on
the full subcategory generated by `J`. -/
theorem functorObjProp_fullSubcategory_ι {DSub : Type u'} [Category.{v'} DSub] (J : DSub ⥤ C) :
    functorObjProp (functorObjProp J).ι = functorObjProp J := by
  ext Y
  exact ⟨fun ⟨d, hd⟩ ↦ hd ▸ d.property, fun hY ↦ ⟨⟨Y, hY⟩, rfl⟩⟩

/-- Passing from an object property `D` to `CategoryTheory.ObjectProperty.isoClosure` leaves
the `D`-detected equivalence relation on every set-valued presheaf unchanged. -/
theorem subcategoryDetectSetoid_isoClosure_iff (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) (X : C)
    (x y : F.obj (op X)) :
    (subcategoryDetectSetoid D.isoClosure F X).r x y ↔
      (subcategoryDetectSetoid D F X).r x y := by
  rw [subcategoryDetectSetoid_rel_iff, subcategoryDetectSetoid_rel_iff]
  refine ⟨fun h Y hY u ↦ h (D.le_isoClosure Y hY) u, fun h Y hY u ↦ ?_⟩
  rcases hY with ⟨Z, hZ, ⟨e⟩⟩
  have heq := h hZ (e.inv ≫ u)
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply] at heq
  have hbij : Function.Bijective (F.map e.inv.op) :=
    (isIso_iff_bijective (F.map e.inv.op)).mp inferInstance
  exact hbij.1 heq

/-- Whenever `D₂ ≤ D₁.isoClosure` and `h : D₁ ≤ D₂`, the comparison
`subcategoryPresheafQuotientOfLE h` is a natural isomorphism on `Cᵒᵖ ⥤ Type w`. -/
theorem isIso_subcategoryPresheafQuotientOfLE_of_le_isoClosure {D₁ D₂ : ObjectProperty C}
    (h : D₁ ≤ D₂) (hiso : D₂ ≤ D₁.isoClosure) :
    IsIso (subcategoryPresheafQuotientOfLE h :
      (subcategoryPresheafQuotient D₂ : (Cᵒᵖ ⥤ Type w) ⥤ _) ⟶
        subcategoryPresheafQuotient D₁) := by
  have : ∀ F : Cᵒᵖ ⥤ Type w, IsIso ((subcategoryPresheafQuotientOfLE h).app F) := fun F ↦ by
    have hfac : (toSubcategoryPresheafQuotient D₂).app F ≫
        (subcategoryPresheafQuotientOfLE h).app F =
        (toSubcategoryPresheafQuotient D₁).app F :=
      NatTrans.congr_app (toSubcategoryPresheafQuotient_comp_ofLE h) F
    rw [isIso_of_comp_toSubcategoryPresheafQuotient_iff hfac]
    intro Y hY x y hxy
    rcases hiso Y hY with ⟨Z, hZ, ⟨e⟩⟩
    let πF := (toSubcategoryPresheafQuotient D₁).app F
    have hnatx := ConcreteCategory.congr_hom (πF.naturality e.inv.op) x
    have hnaty := ConcreteCategory.congr_hom (πF.naturality e.inv.op) y
    simp only [ConcreteCategory.comp_apply] at hnatx hnaty
    have heqZ : πF.app (op Z) (F.map e.inv.op x) = πF.app (op Z) (F.map e.inv.op y) :=
      hnatx.trans ((congrArg (((subcategoryPresheafQuotient D₁).obj F).map e.inv.op) hxy).trans
        hnaty.symm)
    have hZeq := (bijective_toSubcategoryPresheafQuotient_app_app_of_prop F hZ).1 heqZ
    exact ((isIso_iff_bijective (F.map e.inv.op)).mp inferInstance).1 hZeq
  exact NatIso.isIso_of_isIso_app (subcategoryPresheafQuotientOfLE h)

/-- For every object property `D`, the comparison from `CategoryTheory.ObjectProperty.isoClosure`
to `D` is a natural isomorphism of presheaf quotient endofunctors. -/
instance instIsIsoSubcategoryPresheafQuotientOfLEIsoClosure (D : ObjectProperty C) :
    IsIso (subcategoryPresheafQuotientOfLE D.le_isoClosure :
      (subcategoryPresheafQuotient D.isoClosure : (Cᵒᵖ ⥤ Type w) ⥤ _) ⟶
        subcategoryPresheafQuotient D) :=
  isIso_subcategoryPresheafQuotientOfLE_of_le_isoClosure D.le_isoClosure le_rfl

/-- Canonical natural isomorphism identifying the quotient endofunctor of
`CategoryTheory.ObjectProperty.isoClosure` with that of `D` on `Cᵒᵖ ⥤ Type w`. -/
noncomputable def subcategoryPresheafQuotientIsoClosureIso (D : ObjectProperty C) :
    (subcategoryPresheafQuotient D.isoClosure : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)) ≅
      subcategoryPresheafQuotient D :=
  asIso (subcategoryPresheafQuotientOfLE D.le_isoClosure)

/-- Definitional unfolding of `subcategoryPresheafQuotientIsoClosureIso`. -/
lemma subcategoryPresheafQuotientIsoClosureIso_def (D : ObjectProperty C) :
    (subcategoryPresheafQuotientIsoClosureIso D :
      (subcategoryPresheafQuotient D.isoClosure : (Cᵒᵖ ⥤ Type w) ⥤ _) ≅ _) =
      asIso (subcategoryPresheafQuotientOfLE D.le_isoClosure) := rfl

/-- Forward morphism of `subcategoryPresheafQuotientIsoClosureIso D`. -/
@[simp, grind =]
lemma subcategoryPresheafQuotientIsoClosureIso_hom (D : ObjectProperty C) :
    (subcategoryPresheafQuotientIsoClosureIso D :
      (subcategoryPresheafQuotient D.isoClosure : (Cᵒᵖ ⥤ Type w) ⥤ _) ≅ _).hom =
      subcategoryPresheafQuotientOfLE D.le_isoClosure := rfl

/-- Canonical binary-product isomorphism
$(\beta_{\mathcal{D}} F) \times (\beta_{\mathcal{D}} G) \cong \beta_{\mathcal{D}}(F \times G)$
in `Cᵒᵖ ⥤ Type w`. -/
noncomputable def subcategoryPresheafQuotientProdIso (D : ObjectProperty C)
    (F G : Cᵒᵖ ⥤ Type w) :
    (subcategoryPresheafQuotient D).obj F ⨯ (subcategoryPresheafQuotient D).obj G ≅
      (subcategoryPresheafQuotient D).obj (F ⨯ G) :=
  (PreservesLimitPair.iso (subcategoryPresheafQuotient D) F G).symm

/-- Definitional unfolding of `subcategoryPresheafQuotientProdIso`. -/
lemma subcategoryPresheafQuotientProdIso_def (D : ObjectProperty C) (F G : Cᵒᵖ ⥤ Type w) :
    subcategoryPresheafQuotientProdIso D F G =
      (PreservesLimitPair.iso (subcategoryPresheafQuotient D) F G).symm := rfl

/-- Inverse morphism of `subcategoryPresheafQuotientProdIso D F G` is the canonical product
comparison morphism. -/
@[simp, grind =]
lemma subcategoryPresheafQuotientProdIso_inv (D : ObjectProperty C) (F G : Cᵒᵖ ⥤ Type w) :
    (subcategoryPresheafQuotientProdIso D F G).inv =
      prodComparison (subcategoryPresheafQuotient D) F G :=
  PreservesLimitPair.iso_hom (subcategoryPresheafQuotient D) F G

/-- Compatibility of `(subcategoryPresheafQuotientProdIso D F G).hom` with the first product
projection. -/
@[reassoc (attr := simp)]
lemma subcategoryPresheafQuotientProdIso_hom_comp_map_fst (D : ObjectProperty C)
    (F G : Cᵒᵖ ⥤ Type w) :
    (subcategoryPresheafQuotientProdIso D F G).hom ≫
      (subcategoryPresheafQuotient D).map prod.fst = prod.fst :=
  PreservesLimitPair.iso_inv_fst (subcategoryPresheafQuotient D) F G

/-- Compatibility of `(subcategoryPresheafQuotientProdIso D F G).hom` with the second product
projection. -/
@[reassoc (attr := simp)]
lemma subcategoryPresheafQuotientProdIso_hom_comp_map_snd (D : ObjectProperty C)
    (F G : Cᵒᵖ ⥤ Type w) :
    (subcategoryPresheafQuotientProdIso D F G).hom ≫
      (subcategoryPresheafQuotient D).map prod.snd = prod.snd :=
  PreservesLimitPair.iso_inv_snd (subcategoryPresheafQuotient D) F G

end CategoryTheory

end FunctorImageRepleteClosureAndProducts

section ProfiniteForgetBridge

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

private lemma whiskerRight_toProfinite_comp_forgetIso (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    Functor.whiskerRight ((toSubcategoryProfinitePresheafQuotient D).app F)
        (forget Profinite.{w}) ≫
      ((subcategoryProfinitePresheafQuotientForgetIso D).hom.app F) =
      (toSubcategoryPresheafQuotient D).app (F ⋙ forget Profinite.{w}) := by
  ext X x
  have h1 := toSubcategoryProfinitePresheafQuotientApp_app_apply D F X x
  have h2 := subcategoryProfinitePresheafQuotientObjForgetIso_hom_app_mk D F X x
  have h3 := toSubcategoryPresheafQuotient_app_app_apply D (F ⋙ forget Profinite.{w}) X x
  exact (congrArg (((subcategoryProfinitePresheafQuotientObjForgetIso D F).hom.app X)) h1).trans
    (h2.trans h3.symm)

end CategoryTheory

end ProfiniteForgetBridge

section ProfiniteFactoredMonomorphismDetection

open CategoryTheory CompHausLike Limits Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Let `ν : F ⟶ G` be any morphism in `Cᵒᵖ ⥤ Profinite.{w}` factoring across
`(toSubcategoryProfinitePresheafQuotient D).app F` as
`νD : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G` (without assuming `G` is
`D`-separated). Then `νD` is a monomorphism if and only if `ν.app (op Y)` is injective for every
`Y : C` satisfying `D Y`. -/
theorem mono_profinite_of_comp_toSubcategoryQuotient_iff_injective {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} {ν : F ⟶ G}
    {νD : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G}
    (hfac : (toSubcategoryProfinitePresheafQuotient D).app F ≫ νD = ν) :
    Mono νD ↔ ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  let νD' : (subcategoryPresheafQuotient D).obj (F ⋙ forget Profinite.{w}) ⟶
      (G ⋙ forget Profinite.{w}) :=
    ((subcategoryProfinitePresheafQuotientForgetIso D).inv.app F) ≫
      Functor.whiskerRight νD (forget Profinite.{w})
  have hfac' : (toSubcategoryPresheafQuotient D).app (F ⋙ forget Profinite.{w}) ≫ νD' =
      Functor.whiskerRight ν (forget Profinite.{w}) := by
    rw [← whiskerRight_toProfinite_comp_forgetIso D F, Category.assoc,
      ← Category.assoc ((subcategoryProfinitePresheafQuotientForgetIso D).hom.app F),
      Iso.hom_inv_id_app, Category.id_comp, ← Functor.whiskerRight_comp, hfac]
  have hmono_equiv : Mono νD ↔ Mono νD' := by
    rw [mono_profinitePresheaf_iff_forall_injective, NatTrans.mono_iff_mono_app]
    simp only [mono_iff_injective]
    refine forall_congr' fun X ↦ ?_
    let eX := ((subcategoryProfinitePresheafQuotientForgetIso D).app F).app X
    have hbij : Function.Bijective eX.inv := (isIso_iff_bijective eX.inv).mp inferInstance
    refine ⟨fun h q₁ q₂ hq ↦ hbij.1 (h hq), fun h x y hxy ↦ ?_⟩
    obtain ⟨q₁, rfl⟩ := hbij.2 x
    obtain ⟨q₂, rfl⟩ := hbij.2 y
    exact congrArg eX.inv (h hxy)
  exact hmono_equiv.trans (mono_of_comp_toSubcategoryPresheafQuotient_iff_injective hfac')

/-- If `ν : F ⟶ G` in `Cᵒᵖ ⥤ Profinite.{w}` factors across
`(toSubcategoryProfinitePresheafQuotient D).app F` as `νD`, then `νD` is a monomorphism if and
only if `Functor.whiskerLeft D.ι.op ν` is a monomorphism in
`D.FullSubcategoryᵒᵖ ⥤ Profinite.{w}`. -/
theorem mono_profinite_of_comp_toSubcategoryQuotient_iff_mono_whiskerLeft
    {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Profinite.{w}} {ν : F ⟶ G}
    {νD : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G}
    (hfac : (toSubcategoryProfinitePresheafQuotient D).app F ≫ νD = ν) :
    Mono νD ↔ Mono (Functor.whiskerLeft D.ι.op ν) := by
  rw [mono_profinite_of_comp_toSubcategoryQuotient_iff_injective hfac,
    ← mono_subcategoryProfinitePresheafQuotient_map_iff,
    mono_subcategoryProfinitePresheafQuotient_map_iff_mono_whiskerLeft]

/-- Five-way equivalence characterizing monomorphic factored morphisms
`νD : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G` on profinite presheaves. -/
theorem mono_profinite_of_comp_toSubcategoryQuotient_tfae {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} {ν : F ⟶ G}
    {νD : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G}
    (hfac : (toSubcategoryProfinitePresheafQuotient D).app F ≫ νD = ν) :
    List.TFAE [Mono νD,
      ∀ X : Cᵒᵖ, Function.Injective (νD.app X),
      Mono (Functor.whiskerLeft D.ι.op ν),
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)),
      Mono ((subcategoryProfinitePresheafQuotient D).map ν)] := by
  tfae_have 1 ↔ 4 := mono_profinite_of_comp_toSubcategoryQuotient_iff_injective hfac
  tfae_have 1 ↔ 2 := mono_profinitePresheaf_iff_forall_injective νD
  tfae_have 3 ↔ 4 := by
    rw [← mono_subcategoryProfinitePresheafQuotient_map_iff_mono_whiskerLeft,
      mono_subcategoryProfinitePresheafQuotient_map_iff]
  tfae_have 5 ↔ 4 := mono_subcategoryProfinitePresheafQuotient_map_iff D ν
  tfae_finish

/-- When `ν : F ⟶ G` is an epimorphism in `Cᵒᵖ ⥤ Profinite.{w}` factoring across
`(toSubcategoryProfinitePresheafQuotient D).app F` as `νD`, `νD` is an isomorphism if and only if
`ν.app (op Y)` is injective for every `Y : C` satisfying `D Y`. -/
theorem isIso_profinite_of_comp_toSubcategoryQuotient_iff {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} {ν : F ⟶ G} [Epi ν]
    {νD : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G}
    (hfac : (toSubcategoryProfinitePresheafQuotient D).app F ≫ νD = ν) :
    IsIso νD ↔ ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  have hcomp_epi : Epi ((toSubcategoryProfinitePresheafQuotient D).app F ≫ νD) := by rwa [hfac]
  have hepi : Epi νD := epi_of_epi ((toSubcategoryProfinitePresheafQuotient D).app F) νD
  rw [← mono_profinite_of_comp_toSubcategoryQuotient_iff_injective hfac]
  refine ⟨fun _ ↦ inferInstance, fun hmono ↦ ?_⟩
  have hinj := (mono_profinitePresheaf_iff_forall_injective νD).mp hmono
  have hsurj := (epi_profinitePresheaf_iff_forall_surjective νD).mp hepi
  have : ∀ X : Cᵒᵖ, IsIso (νD.app X) := fun X ↦
    CompHausLike.isIso_of_bijective (νD.app X) ⟨hinj X, hsurj X⟩
  exact NatIso.isIso_of_isIso_app νD

end CategoryTheory

end ProfiniteFactoredMonomorphismDetection

section ProfinitePresheafSubcategoryQuotients

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Idempotence of the profinite quotient endofunctor: the canonical projection on
`(subcategoryProfinitePresheafQuotient D).obj F` is a natural isomorphism. -/
instance instIsIsoToSubcategoryProfinitePresheafQuotientAppObj (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    IsIso ((toSubcategoryProfinitePresheafQuotient D).app
      ((subcategoryProfinitePresheafQuotient D).obj F)) :=
  (isSubcategoryProfiniteSeparated_iff_isIso_toApp D _).mp
    (isSubcategoryProfiniteSeparated_quotient_obj D F)

/-- Canonical idempotence isomorphism
$\beta_{\mathcal{D}}^{\mathrm{prof}} F \cong
\beta_{\mathcal{D}}^{\mathrm{prof}}(\beta_{\mathcal{D}}^{\mathrm{prof}} F)$ in
`Cᵒᵖ ⥤ Profinite.{w}`. -/
noncomputable def subcategoryProfinitePresheafQuotientIdempotentIso (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotient D).obj F ≅
      (subcategoryProfinitePresheafQuotient D).obj
        ((subcategoryProfinitePresheafQuotient D).obj F) :=
  asIso ((toSubcategoryProfinitePresheafQuotient D).app
    ((subcategoryProfinitePresheafQuotient D).obj F))

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientIdempotentIso`. -/
lemma subcategoryProfinitePresheafQuotientIdempotentIso_def (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    subcategoryProfinitePresheafQuotientIdempotentIso D F =
      asIso ((toSubcategoryProfinitePresheafQuotient D).app
        ((subcategoryProfinitePresheafQuotient D).obj F)) := rfl

/-- Forward morphism of `subcategoryProfinitePresheafQuotientIdempotentIso D F`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientIdempotentIso_hom (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotientIdempotentIso D F).hom =
      (toSubcategoryProfinitePresheafQuotient D).app
        ((subcategoryProfinitePresheafQuotient D).obj F) := rfl

/-- Every morphism `η : F ⟶ G` into a `D`-separated profinite presheaf `G` factors uniquely
across `(toSubcategoryProfinitePresheafQuotient D).app F`. -/
theorem existsUnique_subcategoryProfinitePresheafQuotient_factorization {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G) :
    ∃! ξ : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G,
      (toSubcategoryProfinitePresheafQuotient D).app F ≫ ξ = η :=
  ⟨descSubcategoryProfinitePresheafQuotient η hG, rfl,
    fun _ hξ ↦ descSubcategoryProfinitePresheafQuotient_unique η hG hξ⟩

/-- Universal bijection between morphisms `(subcategoryProfinitePresheafQuotient D).obj F ⟶ G`
and `F ⟶ G` for any `D`-separated profinite presheaf `G`. -/
def subcategoryProfinitePresheafQuotientHomEquiv {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Profinite.{w}) {G : Cᵒᵖ ⥤ Profinite.{w}}
    (hG : IsSubcategoryProfiniteSeparated D G) :
    ((subcategoryProfinitePresheafQuotient D).obj F ⟶ G) ≃ (F ⟶ G) where
  toFun ξ := (toSubcategoryProfinitePresheafQuotient D).app F ≫ ξ
  invFun η := descSubcategoryProfinitePresheafQuotient η hG
  left_inv _ := (descSubcategoryProfinitePresheafQuotient_unique _ hG rfl).symm
  right_inv _ := rfl

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientHomEquiv`. -/
lemma subcategoryProfinitePresheafQuotientHomEquiv_def {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Profinite.{w}) {G : Cᵒᵖ ⥤ Profinite.{w}}
    (hG : IsSubcategoryProfiniteSeparated D G) :
    subcategoryProfinitePresheafQuotientHomEquiv F hG =
      { toFun := fun ξ ↦ (toSubcategoryProfinitePresheafQuotient D).app F ≫ ξ
        invFun := fun η ↦ descSubcategoryProfinitePresheafQuotient η hG
        left_inv := (subcategoryProfinitePresheafQuotientHomEquiv F hG).left_inv
        right_inv := (subcategoryProfinitePresheafQuotientHomEquiv F hG).right_inv } := rfl

/-- Forward evaluation of `subcategoryProfinitePresheafQuotientHomEquiv F hG`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientHomEquiv_apply {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Profinite.{w}) {G : Cᵒᵖ ⥤ Profinite.{w}}
    (hG : IsSubcategoryProfiniteSeparated D G)
    (ξ : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G) :
    subcategoryProfinitePresheafQuotientHomEquiv F hG ξ =
      (toSubcategoryProfinitePresheafQuotient D).app F ≫ ξ := rfl

/-- Inverse evaluation of `subcategoryProfinitePresheafQuotientHomEquiv F hG`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientHomEquiv_symm_apply {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Profinite.{w}) {G : Cᵒᵖ ⥤ Profinite.{w}}
    (hG : IsSubcategoryProfiniteSeparated D G) (η : F ⟶ G) :
    (subcategoryProfinitePresheafQuotientHomEquiv F hG).symm η =
      descSubcategoryProfinitePresheafQuotient η hG := rfl

private lemma whiskerRight_ofLE_comp_forgetIso {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    Functor.whiskerRight ((subcategoryProfinitePresheafQuotientOfLE h).app F)
        (forget Profinite.{w}) ≫
      ((subcategoryProfinitePresheafQuotientForgetIso D₁).hom.app F) =
      ((subcategoryProfinitePresheafQuotientForgetIso D₂).hom.app F) ≫
        (subcategoryPresheafQuotientOfLE h).app (F ⋙ forget Profinite.{w}) := by
  have hepi : Epi (Functor.whiskerRight ((toSubcategoryProfinitePresheafQuotient D₂).app F)
      (forget Profinite.{w})) :=
    (NatTrans.epi_iff_epi_app _).mpr fun X ↦
      (epi_iff_surjective _).mpr
        (surjective_toSubcategoryProfinitePresheafQuotient_app_app D₂ F X)
  apply (cancel_epi (Functor.whiskerRight ((toSubcategoryProfinitePresheafQuotient D₂).app F)
    (forget Profinite.{w}))).mp
  have hcomp_prof := NatTrans.congr_app (toSubcategoryProfinitePresheafQuotient_comp_ofLE h) F
  have hcomp_set := NatTrans.congr_app (toSubcategoryPresheafQuotient_comp_ofLE h)
    (F ⋙ forget Profinite.{w})
  simp only [NatTrans.comp_app] at hcomp_prof hcomp_set
  rw [← Category.assoc, ← Functor.whiskerRight_comp, hcomp_prof,
    whiskerRight_toProfinite_comp_forgetIso D₁ F, ← Category.assoc,
    whiskerRight_toProfinite_comp_forgetIso D₂ F, hcomp_set]

/-- Whenever `D₂ ≤ D₁.isoClosure` and `h : D₁ ≤ D₂`, the comparison
`subcategoryProfinitePresheafQuotientOfLE h` is a natural isomorphism on
`Cᵒᵖ ⥤ Profinite.{w}`. -/
theorem isIso_subcategoryProfinitePresheafQuotientOfLE_of_le_isoClosure
    {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) (hiso : D₂ ≤ D₁.isoClosure) :
    IsIso (subcategoryProfinitePresheafQuotientOfLE h :
      (subcategoryProfinitePresheafQuotient D₂ : (Cᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶
        subcategoryProfinitePresheafQuotient D₁) := by
  have hIsoSet := isIso_subcategoryPresheafQuotientOfLE_of_le_isoClosure.{w} h hiso
  have : ∀ F : Cᵒᵖ ⥤ Profinite.{w},
      IsIso ((subcategoryProfinitePresheafQuotientOfLE h).app F) := fun F ↦ by
    have hcomm := whiskerRight_ofLE_comp_forgetIso h F
    have : IsIso (((subcategoryProfinitePresheafQuotientForgetIso D₂).hom.app F) ≫
        (subcategoryPresheafQuotientOfLE h).app (F ⋙ forget Profinite.{w})) := inferInstance
    rw [← hcomm] at this
    have hIsoWhisker : IsIso (Functor.whiskerRight
        ((subcategoryProfinitePresheafQuotientOfLE h).app F) (forget Profinite.{w})) :=
      IsIso.of_isIso_comp_right _ ((subcategoryProfinitePresheafQuotientForgetIso D₁).hom.app F)
    have : ∀ X : Cᵒᵖ, IsIso (((subcategoryProfinitePresheafQuotientOfLE h).app F).app X) :=
      fun X ↦ by
        have : IsIso ((forget Profinite.{w}).map
            (((subcategoryProfinitePresheafQuotientOfLE h).app F).app X)) :=
          inferInstanceAs (IsIso ((Functor.whiskerRight
            ((subcategoryProfinitePresheafQuotientOfLE h).app F)
            (forget Profinite.{w})).app X))
        exact isIso_of_reflects_iso _ (forget Profinite.{w})
    exact NatIso.isIso_of_isIso_app ((subcategoryProfinitePresheafQuotientOfLE h).app F)
  exact NatIso.isIso_of_isIso_app (subcategoryProfinitePresheafQuotientOfLE h)

/-- For every object property `D`, the comparison from `CategoryTheory.ObjectProperty.isoClosure`
to `D` is a natural isomorphism of profinite presheaf quotient endofunctors. -/
instance instIsIsoSubcategoryProfinitePresheafQuotientOfLEIsoClosure (D : ObjectProperty C) :
    IsIso (subcategoryProfinitePresheafQuotientOfLE D.le_isoClosure :
      (subcategoryProfinitePresheafQuotient D.isoClosure : (Cᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶
        subcategoryProfinitePresheafQuotient D) :=
  isIso_subcategoryProfinitePresheafQuotientOfLE_of_le_isoClosure D.le_isoClosure le_rfl

/-- Canonical natural isomorphism identifying `subcategoryProfinitePresheafQuotient D.isoClosure`
with `subcategoryProfinitePresheafQuotient D` on `Cᵒᵖ ⥤ Profinite.{w}`. -/
noncomputable def subcategoryProfinitePresheafQuotientIsoClosureIso (D : ObjectProperty C) :
    (subcategoryProfinitePresheafQuotient D.isoClosure :
      (Cᵒᵖ ⥤ Profinite.{w}) ⥤ (Cᵒᵖ ⥤ Profinite.{w})) ≅
      subcategoryProfinitePresheafQuotient D :=
  asIso (subcategoryProfinitePresheafQuotientOfLE D.le_isoClosure)

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientIsoClosureIso`. -/
lemma subcategoryProfinitePresheafQuotientIsoClosureIso_def (D : ObjectProperty C) :
    (subcategoryProfinitePresheafQuotientIsoClosureIso D :
      (subcategoryProfinitePresheafQuotient D.isoClosure : (Cᵒᵖ ⥤ Profinite.{w}) ⥤ _) ≅ _) =
      asIso (subcategoryProfinitePresheafQuotientOfLE D.le_isoClosure) := rfl

/-- Forward morphism of `subcategoryProfinitePresheafQuotientIsoClosureIso D`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientIsoClosureIso_hom (D : ObjectProperty C) :
    (subcategoryProfinitePresheafQuotientIsoClosureIso D :
      (subcategoryProfinitePresheafQuotient D.isoClosure : (Cᵒᵖ ⥤ Profinite.{w}) ⥤ _) ≅ _).hom =
      subcategoryProfinitePresheafQuotientOfLE D.le_isoClosure := rfl

/-- Canonical binary-product isomorphism
$(\beta_{\mathcal{D}}^{\mathrm{prof}} F) \times (\beta_{\mathcal{D}}^{\mathrm{prof}} G) \cong
\beta_{\mathcal{D}}^{\mathrm{prof}}(F \times G)$ in `Cᵒᵖ ⥤ Profinite.{w}`. -/
noncomputable def subcategoryProfinitePresheafQuotientProdIso (D : ObjectProperty C)
    (F G : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotient D).obj F ⨯
      (subcategoryProfinitePresheafQuotient D).obj G ≅
      (subcategoryProfinitePresheafQuotient D).obj (F ⨯ G) :=
  (PreservesLimitPair.iso (subcategoryProfinitePresheafQuotient D) F G).symm

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientProdIso`. -/
lemma subcategoryProfinitePresheafQuotientProdIso_def (D : ObjectProperty C)
    (F G : Cᵒᵖ ⥤ Profinite.{w}) :
    subcategoryProfinitePresheafQuotientProdIso D F G =
      (PreservesLimitPair.iso (subcategoryProfinitePresheafQuotient D) F G).symm := rfl

/-- Inverse morphism of `subcategoryProfinitePresheafQuotientProdIso D F G` is the canonical
product comparison morphism. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientProdIso_inv (D : ObjectProperty C)
    (F G : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotientProdIso D F G).inv =
      prodComparison (subcategoryProfinitePresheafQuotient D) F G :=
  PreservesLimitPair.iso_hom (subcategoryProfinitePresheafQuotient D) F G

/-- Compatibility of `(subcategoryProfinitePresheafQuotientProdIso D F G).hom` with the first
product projection. -/
@[reassoc (attr := simp)]
lemma subcategoryProfinitePresheafQuotientProdIso_hom_comp_map_fst (D : ObjectProperty C)
    (F G : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotientProdIso D F G).hom ≫
      (subcategoryProfinitePresheafQuotient D).map prod.fst = prod.fst :=
  PreservesLimitPair.iso_inv_fst (subcategoryProfinitePresheafQuotient D) F G

/-- Compatibility of `(subcategoryProfinitePresheafQuotientProdIso D F G).hom` with the second
product projection. -/
@[reassoc (attr := simp)]
lemma subcategoryProfinitePresheafQuotientProdIso_hom_comp_map_snd (D : ObjectProperty C)
    (F G : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotientProdIso D F G).hom ≫
      (subcategoryProfinitePresheafQuotient D).map prod.snd = prod.snd :=
  PreservesLimitPair.iso_inv_snd (subcategoryProfinitePresheafQuotient D) F G

end CategoryTheory

end ProfinitePresheafSubcategoryQuotients
