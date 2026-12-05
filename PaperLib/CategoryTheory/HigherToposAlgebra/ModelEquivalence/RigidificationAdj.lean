module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.EnrichedColimits
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.EnrichedLimits
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.SubThickening
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.HornThickening.Gluing
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# Cordier–Lurie Rigidification Adjunction `ℭ ⊣ N_Δ`

This file constructs the Cordier–Lurie rigidification functor
`rigidification : SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}` as the left Kan extension of the
cosimplicial simplicial-thickening object `⦋n⦌ ↦ ℭ[Δ^n]` along the Yoneda embedding, proves it is
left adjoint to `CategoryTheory.simplicialNerveFunctor.{u, u}`, identifies the rigidification of
standard simplices and inner horns, and expresses the rigidified inner horn inclusions as pushouts
of the corresponding hom-object inclusions `twoObjCatFunctor.map (TauCeti.hornPaths ⊥ ⊤ ⟨i⟩).ι`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial

universe u

namespace CategoryTheory.EnrichedCat

/-! ### 1. Cosimplicial Thickening and the Rigidification Adjunction -/

section Adjunction

/-- The cosimplicial simplicial category `⦋n⦌ ↦ ℭ[Δ^n] = SimplicialThickening (ULift (Fin (n+1)))`
whose restricted Yoneda functor is the homotopy coherent simplicial nerve. -/
@[expose] def simplicialThickeningCosimplicial :
    SimplexCategory ⥤ EnrichedCat.{u, u + 1, u} SSet.{u} where
  obj n := EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.len + 1))))
  map f := homOfFunctor (SimplicialThickening.functor f.toOrderHom.uliftMap)
  map_id _ :=
    (congrArg homOfFunctor (SimplicialThickening.functor_id _)).trans (homOfFunctor_id _)
  map_comp f g :=
    (congrArg homOfFunctor
      (SimplicialThickening.functor_comp f.toOrderHom.uliftMap g.toOrderHom.uliftMap)).trans
      (homOfFunctor_comp _ _)

@[simp] lemma simplicialThickeningCosimplicial_obj (n : SimplexCategory) :
    simplicialThickeningCosimplicial.{u}.obj n =
      EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.len + 1)))) := rfl

@[simp] lemma simplicialThickeningCosimplicial_map {m n : SimplexCategory} (f : m ⟶ n) :
    simplicialThickeningCosimplicial.{u}.map f =
      homOfFunctor (SimplicialThickening.functor f.toOrderHom.uliftMap) := rfl

/-- View a morphism `simplicialThickeningCosimplicial.obj ⦋n⦌ ⟶ C` as an `n`-simplex of
`simplicialNerveFunctor.obj C`. -/
@[expose] def toSimplicialNerveSimplex {n : ℕ} {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : simplicialThickeningCosimplicial.{u}.obj ⦋n⦌ ⟶ C) :
    (CategoryTheory.simplicialNerveFunctor.{u, u}.obj C).obj (op ⦋n⦌) :=
  F

instance instHasColimitsOfSizeZeroUEnrichedCatSSet :
    HasColimitsOfSize.{0, u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
  hasColimitsOfSizeShrink.{0, u, u, u} (EnrichedCat.{u, u + 1, u} SSet.{u})

instance instHasPointwiseLeftKanExtensionSimplicialThickening :
    (uliftYoneda.{u} (C := SimplexCategory)).HasPointwiseLeftKanExtension
      simplicialThickeningCosimplicial.{u} :=
  fun _ ↦ inferInstance

/-- The Cordier–Lurie rigidification functor `ℭ : SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}`,
defined as the pointwise left Kan extension of `simplicialThickeningCosimplicial` along
`SSet.stdSimplex = uliftYoneda`. -/
noncomputable def rigidification : SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u} :=
  (uliftYoneda.{u} (C := SimplexCategory)).leftKanExtension simplicialThickeningCosimplicial.{u}

/-- The restricted `uliftYoneda` of `simplicialThickeningCosimplicial` is naturally isomorphic to
`CategoryTheory.simplicialNerveFunctor.{u, u}`. -/
def restrictedULiftYonedaIsoSimplicialNerve :
    Presheaf.restrictedULiftYoneda.{u} simplicialThickeningCosimplicial.{u} ≅
      CategoryTheory.simplicialNerveFunctor.{u, u} :=
  NatIso.ofComponents
    (fun C ↦ NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun ⟨G⟩ ↦ G
          invFun := fun G ↦ ⟨G⟩
          left_inv := fun ⟨_⟩ ↦ rfl
          right_inv := fun _ ↦ rfl })
      (fun {m n} f ↦ by
        ext ⟨G⟩
        exact EnrichedCat.comp_eq
          (simplicialThickeningCosimplicial.{u}.map f.unop) G))
    (fun {C D} F ↦ by
      ext n ⟨G⟩
      let G' : (SimplicialNerve (ForgetEnrichment SSet.{u} C)).obj n := G
      let F' : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} C)
          (ForgetEnrichment SSet.{u} D) := functorOfHom F
      change (G ≫ F : (SimplicialNerve (ForgetEnrichment SSet.{u} D)).obj n) =
        (simplicialNerveMap F').app n G'
      rw [simplicialNerveMap_app]
      exact EnrichedCat.comp_eq G F)

/-- The Cordier–Lurie rigidification adjunction
`rigidification.{u} ⊣ CategoryTheory.simplicialNerveFunctor.{u, u}`. -/
noncomputable def rigidificationAdj :
    rigidification.{u} ⊣ CategoryTheory.simplicialNerveFunctor.{u, u} :=
  (Presheaf.restrictedULiftYonedaAdjunction.{u}
    ((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit
      simplicialThickeningCosimplicial.{u})).ofNatIsoRight
    restrictedULiftYonedaIsoSimplicialNerve.{u}

instance instIsLeftAdjointRigidification : rigidification.{u}.IsLeftAdjoint :=
  rigidificationAdj.{u}.isLeftAdjoint

instance instPreservesColimitsOfSizeRigidification :
    PreservesColimitsOfSize.{u, u} rigidification.{u} :=
  rigidificationAdj.{u}.leftAdjoint_preservesColimits

/-- The natural isomorphism `SSet.stdSimplex ⋙ rigidification ≅ simplicialThickeningCosimplicial`.
-/
noncomputable def rigidificationStdSimplexIsoNat :
    SSet.stdSimplex.{u} ⋙ rigidification.{u} ≅ simplicialThickeningCosimplicial.{u} :=
  (asIso ((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit
    simplicialThickeningCosimplicial.{u})).symm

/-- For every `n : ℕ`, the canonical isomorphism
`rigidification.obj Δ[n] ≅ simplicialThickeningCosimplicial.obj ⦋n⦌`. -/
noncomputable def rigidificationStdSimplexIso (n : ℕ) :
    rigidification.{u}.obj Δ[n] ≅ simplicialThickeningCosimplicial.{u}.obj ⦋n⦌ :=
  rigidificationStdSimplexIsoNat.{u}.app ⦋n⦌

@[reassoc]
lemma rigidification_map_stdSimplex_comp_iso {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    rigidification.{u}.map (SSet.stdSimplex.{u}.map f) ≫
        (rigidificationStdSimplexIso.{u} n).hom =
      (rigidificationStdSimplexIso.{u} m).hom ≫
        simplicialThickeningCosimplicial.{u}.map f :=
  rigidificationStdSimplexIsoNat.{u}.hom.naturality f

@[reassoc]
lemma rigidification_inv_comp_map_stdSimplex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (rigidificationStdSimplexIso.{u} m).inv ≫
        rigidification.{u}.map (SSet.stdSimplex.{u}.map f) =
      simplicialThickeningCosimplicial.{u}.map f ≫
        (rigidificationStdSimplexIso.{u} n).inv :=
  (rigidificationStdSimplexIsoNat.{u}.inv.naturality f).symm

/-- On standard simplices, the adjunction bijection `rigidificationAdj.homEquiv` sends
`F : rigidification.obj Δ[n] ⟶ C` to the `n`-simplex `(rigidificationStdSimplexIso n).inv ≫ F`
of `SimplicialNerve C`. -/
lemma yonedaEquiv_rigidificationAdj_homEquiv {n : ℕ}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : rigidification.{u}.obj Δ[n] ⟶ C) :
    SSet.yonedaEquiv (rigidificationAdj.{u}.homEquiv Δ[n] C F) =
      toSimplicialNerveSimplex ((rigidificationStdSimplexIso.{u} n).inv ≫ F) := by
  let α := (uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit
    simplicialThickeningCosimplicial.{u}
  have h0 : rigidificationAdj.{u}.homEquiv Δ[n] C F =
      (Presheaf.restrictedULiftYonedaAdjunction.{u} α).homEquiv Δ[n] C F ≫
        restrictedULiftYonedaIsoSimplicialNerve.{u}.hom.app C :=
    Adjunction.homEquiv_ofNatIsoRight_apply _ _ _
  have h2 := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u} α F
    (SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋n⦌) OrderHom.id)
  have hid : uliftYonedaEquiv.{u}.symm
      (SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋n⦌) OrderHom.id) =
      𝟙 (uliftYoneda.{u}.obj ⦋n⦌) :=
    uliftYonedaEquiv.{u}.injective rfl
  have hmap : (uliftYoneda.{u}.leftKanExtension simplicialThickeningCosimplicial.{u}).map
      (uliftYonedaEquiv.{u}.symm
        (SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋n⦌) OrderHom.id)) =
      𝟙 ((uliftYoneda.{u}.leftKanExtension simplicialThickeningCosimplicial.{u}).obj
        (uliftYoneda.{u}.obj ⦋n⦌)) := by
    rw [hid]
    exact (uliftYoneda.{u}.leftKanExtension simplicialThickeningCosimplicial.{u}).map_id _
  change ((rigidificationAdj.{u}.homEquiv Δ[n] C F).app (op ⦋n⦌))
    (SSet.stdSimplex.objMk OrderHom.id) = _
  rw [h0]
  change toSimplicialNerveSimplex
    ((((Presheaf.restrictedULiftYonedaAdjunction.{u} α).homEquiv Δ[n] C F).app (op ⦋n⦌)
      (SSet.stdSimplex.objMk OrderHom.id)).down) = _
  rw [congrArg (fun x ↦ toSimplicialNerveSimplex x.down) h2]
  change toSimplicialNerveSimplex
    (α.app ⦋n⦌ ≫
      (uliftYoneda.{u}.leftKanExtension simplicialThickeningCosimplicial.{u}).map
        (uliftYonedaEquiv.{u}.symm
          (SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋n⦌) OrderHom.id)) ≫ F) = _
  rw [hmap]
  exact congrArg toSimplicialNerveSimplex
    (congrArg (α.app ⦋n⦌ ≫ ·) (Category.id_comp F))

lemma yonedaEquiv_rigidificationAdj_homEquiv_symm {n : ℕ}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (g : Δ[n] ⟶ CategoryTheory.simplicialNerveFunctor.{u, u}.obj C) :
    toSimplicialNerveSimplex
        ((rigidificationStdSimplexIso.{u} n).inv ≫ (rigidificationAdj.{u}.homEquiv Δ[n] C).symm g) =
      SSet.yonedaEquiv g := by
  rw [← yonedaEquiv_rigidificationAdj_homEquiv, Equiv.apply_symm_apply]

end Adjunction


/-! ### 2. Rigidification of Inner Horns -/

section InnerHorns

/-- The inclusion `TauCeti.HornThickening.ι J c` bundled as a morphism in `EnrichedCat SSet`. -/
@[expose] def hornThickeningIncl (J : Type u) [LinearOrder J] [BoundedOrder J] [Nontrivial J]
    (c : J) :
    EnrichedCat.of SSet.{u} (TauCeti.HornThickening J c) ⟶
      EnrichedCat.of SSet.{u} (SimplicialThickening J) :=
  homOfFunctor (TauCeti.HornThickening.ι J c)

/-- `TauCeti.hornPaths ⊥ ⊤ c` contains all interior composites. -/
lemma containsInteriorComp_hornPaths {J : Type u} [LinearOrder J] [BoundedOrder J]
    (c : J) : ContainsInteriorComp (TauCeti.hornPaths (⊥ : J) ⊤ c) := by
  rintro y hy₁ hy₂ q _ ⟨⟨s, t⟩, rfl⟩
  exact (TauCeti.mem_hornPaths_iff c _).2 (Or.inr ⟨y, hy₁, hy₂, Or.inl (s.obj 0).right⟩)

private lemma hornHom_eq_subHom {J : Type u} [LinearOrder J] [BoundedOrder J]
    (c x y : J) :
    TauCeti.hornHom c x y = subHom (TauCeti.hornPaths (⊥ : J) ⊤ c) x y := by
  by_cases h : x = ⊥ ∧ y = ⊤
  · obtain ⟨rfl, rfl⟩ := h
    rw [TauCeti.hornHom_bot_top, subHom_bot_top]
  · rw [TauCeti.hornHom_eq_top c h, subHom_eq_top _ h]

/-- Canonical isomorphism between `TauCeti.HornThickening J c` and
`SubThickening J (TauCeti.hornPaths ⊥ ⊤ c) _`. -/
def hornThickeningIsoSubThickening {J : Type u} [LinearOrder J] [BoundedOrder J] [Nontrivial J]
    (c : J) :
    EnrichedCat.of SSet.{u} (TauCeti.HornThickening J c) ≅
      EnrichedCat.of SSet.{u}
        (SubThickening J (TauCeti.hornPaths (⊥ : J) ⊤ c) (containsInteriorComp_hornPaths c)) where
  hom := homOfFunctor
    { obj x := ⟨x.as⟩
      map x y := eqToHom (congrArg SSet.Subcomplex.toSSet (hornHom_eq_subHom c x.as y.as))
      map_id x := by
        rw [← cancel_mono (subHom (TauCeti.hornPaths ⊥ ⊤ c) x.as x.as).ι, Category.assoc,
          eqToHom_subcomplex_ι (hornHom_eq_subHom c x.as x.as),
          TauCeti.HornThickening.eId_ι, SubThickening.eId_ι]
      map_comp x y z := by
        rw [← cancel_mono (subHom (TauCeti.hornPaths ⊥ ⊤ c) x.as z.as).ι, Category.assoc,
          Category.assoc, eqToHom_subcomplex_ι (hornHom_eq_subHom c x.as z.as),
          SubThickening.eComp_ι, tensorHom_comp_tensorHom_assoc,
          eqToHom_subcomplex_ι (hornHom_eq_subHom c x.as y.as),
          eqToHom_subcomplex_ι (hornHom_eq_subHom c y.as z.as),
          TauCeti.HornThickening.eComp_ι] }
  inv := homOfFunctor
    { obj x := ⟨x.as⟩
      map x y := eqToHom (congrArg SSet.Subcomplex.toSSet (hornHom_eq_subHom c x.as y.as).symm)
      map_id x := by
        rw [← cancel_mono (TauCeti.hornHom c x.as x.as).ι, Category.assoc,
          eqToHom_subcomplex_ι (hornHom_eq_subHom c x.as x.as).symm,
          SubThickening.eId_ι, TauCeti.HornThickening.eId_ι]
      map_comp x y z := by
        rw [← cancel_mono (TauCeti.hornHom c x.as z.as).ι, Category.assoc, Category.assoc,
          eqToHom_subcomplex_ι (hornHom_eq_subHom c x.as z.as).symm,
          TauCeti.HornThickening.eComp_ι, tensorHom_comp_tensorHom_assoc,
          eqToHom_subcomplex_ι (hornHom_eq_subHom c x.as y.as).symm,
          eqToHom_subcomplex_ι (hornHom_eq_subHom c y.as z.as).symm,
          SubThickening.eComp_ι] }
  hom_inv_id := by
    rw [← homOfFunctor_comp, ← homOfFunctor_id]
    refine congrArg homOfFunctor (EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_)
    exact (Category.comp_id _).trans
      ((eqToHom_trans (congrArg SSet.Subcomplex.toSSet (hornHom_eq_subHom c x.as y.as))
        (congrArg SSet.Subcomplex.toSSet (hornHom_eq_subHom c x.as y.as).symm)).trans
        (eqToHom_refl _ _))
  inv_hom_id := by
    rw [← homOfFunctor_comp, ← homOfFunctor_id]
    refine congrArg homOfFunctor (EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_)
    exact (Category.comp_id _).trans
      ((eqToHom_trans (congrArg SSet.Subcomplex.toSSet (hornHom_eq_subHom c x.as y.as).symm)
        (congrArg SSet.Subcomplex.toSSet (hornHom_eq_subHom c x.as y.as))).trans
        (eqToHom_refl _ _))

@[reassoc]
lemma hornThickeningIsoSubThickening_hom_ι {J : Type u} [LinearOrder J] [BoundedOrder J]
    [Nontrivial J] (c : J) :
    (hornThickeningIsoSubThickening c).hom ≫ SubThickening.ι (containsInteriorComp_hornPaths c) =
      hornThickeningIncl J c := by
  rw [SubThickening.ι_def]
  dsimp only [hornThickeningIsoSubThickening, hornThickeningIncl]
  rw [← homOfFunctor_comp]
  refine congrArg homOfFunctor (EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_)
  exact (Category.comp_id _).trans (eqToHom_subcomplex_ι (hornHom_eq_subHom c x.as y.as))

instance mono_hornThickeningIncl {J : Type u} [LinearOrder J] [BoundedOrder J] [Nontrivial J]
    (c : J) : Mono (hornThickeningIncl J c) := by
  rw [← hornThickeningIsoSubThickening_hom_ι]
  exact mono_comp _ _

/-- `hornThickeningIncl J c` is a pushout of `twoObjCatFunctor.map (hornPaths ⊥ ⊤ c).ι`. -/
theorem isPushout_hornThickening_ι {J : Type u} [LinearOrder J] [BoundedOrder J] [Nontrivial J]
    (c : J) :
    IsPushout
      (twoObjCatFunctor.map (TauCeti.hornPaths (⊥ : J) ⊤ c).ι)
      (SubThickening.fromTwoObjCat (containsInteriorComp_hornPaths c) ≫
        (hornThickeningIsoSubThickening c).inv)
      ((twoObjCatFunctor.mapIso
          (SSet.Subcomplex.topIso
            (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)))).inv ≫
        SubThickening.fromTwoObjCat containsInteriorComp_top ≫
        SubThickening.isoTop.hom)
      (hornThickeningIncl J c) := by
  let X := SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)
  have h1 := SubThickening.isPushout_homOfLE
    (hA := containsInteriorComp_hornPaths (J := J) c)
    (hB := containsInteriorComp_top (J := J)) le_top
  have htop : SSet.Subcomplex.homOfLE (le_top : TauCeti.hornPaths (⊥ : J) ⊤ c ≤ ⊤) ≫
      (SSet.Subcomplex.topIso X).hom = (TauCeti.hornPaths (⊥ : J) ⊤ c).ι := rfl
  refine h1.of_iso (Iso.refl _) (twoObjCatFunctor.mapIso (SSet.Subcomplex.topIso X))
    (hornThickeningIsoSubThickening c).symm SubThickening.isoTop ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← Functor.map_comp, htop]
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
  · rw [Functor.mapIso_hom, Functor.mapIso_inv, ← Functor.map_comp_assoc,
      Iso.hom_inv_id, Functor.map_id, Category.id_comp]
  · rw [Iso.symm_hom, SubThickening.isoTop_hom, SubThickening.homOfLE_comp_ι,
      ← hornThickeningIsoSubThickening_hom_ι, Iso.inv_hom_id_assoc]

private lemma hornThickening_δ_comp_δ {n : ℕ} {i j k : Fin (n + 3)}
    (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    (SimplicialThickening.functor
        (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))).toOrderHom.uliftMap).comp
        SSet.{u} (TauCeti.HornThickening.δ j hj) =
      (SimplicialThickening.functor
        (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))).toOrderHom.uliftMap).comp
        SSet.{u} (TauCeti.HornThickening.δ k hk) := by
  have hcomp :
      homOfFunctor ((SimplicialThickening.functor
        (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))).toOrderHom.uliftMap).comp
          SSet.{u} (TauCeti.HornThickening.δ j hj)) =
      homOfFunctor ((SimplicialThickening.functor
        (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))).toOrderHom.uliftMap).comp
          SSet.{u} (TauCeti.HornThickening.δ k hk)) := by
    apply (cancel_mono (hornThickeningIncl (ULift.{u} (Fin (n + 3))) ⟨i⟩)).1
    dsimp only [hornThickeningIncl]
    rw [← homOfFunctor_comp, ← homOfFunctor_comp]
    congr 1
    rw [EnrichedFunctor.comp_assoc, EnrichedFunctor.comp_assoc,
      TauCeti.HornThickening.δ_comp_ι, TauCeti.HornThickening.δ_comp_ι,
      ← SimplicialThickening.functor_comp, ← SimplicialThickening.functor_comp]
    congr 1
    obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨k', rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    have hle : j' ≤ k' := Nat.le_of_lt_succ hjk
    have hδ : SimplexCategory.δ k' ≫ SimplexCategory.δ j'.castSucc =
        SimplexCategory.δ j' ≫ SimplexCategory.δ k'.succ :=
      (SimplexCategory.δ_comp_δ hle).symm
    ext ⟨x⟩
    exact congrArg (fun a : Fin (n + 3) ↦ a.val)
      (congrArg (fun φ : ⦋n⦌ ⟶ ⦋n + 2⦌ ↦ φ.toOrderHom x) hδ)
  exact hcomp

private lemma horn_isCompatible_of_hom_nerve {n : ℕ} {i : Fin (n + 3)}
    {D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (g : (Λ[n + 2, i] : SSet.{u}) ⟶ CategoryTheory.simplicialNerveFunctor.{u, u}.obj D) :
    ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (SimplicialThickening.functor
          (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))).toOrderHom.uliftMap).comp SSet.{u}
          (SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ g)) =
        (SimplicialThickening.functor
          (SimplexCategory.δ
            (j.castPred (Fin.ne_last_of_lt hjk))).toOrderHom.uliftMap).comp SSet.{u}
          (SSet.yonedaEquiv (SSet.horn.ι i k hk ≫ g)) := by
  intro j k hj hk hjk
  have hcomp := (SSet.horn.isCompatible_iff _).1 (SSet.horn.IsCompatible.of_hom g) j k hj hk hjk
  have h' := congrArg SSet.yonedaEquiv hcomp
  have key (m : Fin (n + 2)) (r : Fin (n + 3)) (hr : r ≠ i) :
      SSet.yonedaEquiv (SSet.stdSimplex.δ m ≫ SSet.horn.ι i r hr ≫ g) =
        (SimplicialThickening.functor (SimplexCategory.δ m).toOrderHom.uliftMap).comp
          SSet.{u} (SSet.yonedaEquiv (SSet.horn.ι i r hr ≫ g)) := by
    rw [← SSet.yonedaEquiv.symm_apply_apply (SSet.horn.ι i r hr ≫ g),
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    rfl
  rw [key, key] at h'
  exact h'

private noncomputable def hornThickeningToNerve {n : ℕ} {i : Fin (n + 3)}
    {D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : EnrichedCat.of SSet.{u} (TauCeti.HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩) ⟶ D) :
    (Λ[n + 2, i] : SSet.{u}) ⟶ CategoryTheory.simplicialNerveFunctor.{u, u}.obj D :=
  SSet.horn.IsCompatible.desc
    (f := fun j hj ↦ SSet.yonedaEquiv.symm
      (show (CategoryTheory.simplicialNerveFunctor.{u, u}.obj D) _⦋n + 1⦌ from
        (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom F)))
    (by
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine (EnrichedFunctor.comp_assoc (V := SSet.{u}) _ _ _).symm.trans <|
        Eq.trans ?_ (EnrichedFunctor.comp_assoc (V := SSet.{u}) _ _ _)
      exact congrArg (EnrichedFunctor.comp SSet.{u} · (functorOfHom F))
        (hornThickening_δ_comp_δ hj hk hjk))

private noncomputable def nerveToHornThickening {n : ℕ} {i : Fin (n + 3)}
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
    {D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (g : (Λ[n + 2, i] : SSet.{u}) ⟶ CategoryTheory.simplicialNerveFunctor.{u, u}.obj D) :
    EnrichedCat.of SSet.{u} (TauCeti.HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩) ⟶ D :=
  (TauCeti.HornThickening.exists_desc (D := ForgetEnrichment SSet.{u} D) h₀ h₁
    (fun j hj ↦ SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ g))
    (horn_isCompatible_of_hom_nerve g)).choose

/-- Universal bijection identifying morphisms out of `TauCeti.HornThickening` with morphisms out
of `Λ[n + 2, i]` into `SimplicialNerve D`. -/
private noncomputable def hornThickeningHomEquiv {n : ℕ} {i : Fin (n + 3)}
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
    (D : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    (EnrichedCat.of SSet.{u} (TauCeti.HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩) ⟶ D) ≃
      ((Λ[n + 2, i] : SSet.{u}) ⟶ CategoryTheory.simplicialNerveFunctor.{u, u}.obj D) where
  toFun := hornThickeningToNerve
  invFun := nerveToHornThickening h₀ h₁
  left_inv F := by
    apply TauCeti.HornThickening.enrichedFunctor_ext (D := ForgetEnrichment SSet.{u} D) h₀ h₁
    intro j hj
    have hspec := (TauCeti.HornThickening.exists_desc (D := ForgetEnrichment SSet.{u} D) h₀ h₁
      (fun r hr ↦ SSet.yonedaEquiv (SSet.horn.ι i r hr ≫ hornThickeningToNerve F))
      (horn_isCompatible_of_hom_nerve (hornThickeningToNerve F))).choose_spec j hj
    exact hspec.trans <|
      (congrArg SSet.yonedaEquiv (SSet.horn.IsCompatible.ι_desc _ j hj)).trans
      (Equiv.apply_symm_apply _ _)
  right_inv g := by
    apply SSet.horn.hom_ext'
    intro j hj
    refine (SSet.horn.IsCompatible.ι_desc _ j hj).trans ?_
    have hspec := (TauCeti.HornThickening.exists_desc (D := ForgetEnrichment SSet.{u} D) h₀ h₁
      (fun r hr ↦ SSet.yonedaEquiv (SSet.horn.ι i r hr ≫ g))
      (horn_isCompatible_of_hom_nerve g)).choose_spec j hj
    exact (congrArg SSet.yonedaEquiv.symm hspec).trans (Equiv.symm_apply_apply _ _)

private lemma hornThickeningHomEquiv_naturality {n : ℕ} {i : Fin (n + 3)}
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
    {D E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : EnrichedCat.of SSet.{u} (TauCeti.HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩) ⟶ D)
    (H : D ⟶ E) :
    hornThickeningHomEquiv h₀ h₁ E (F ≫ H) =
      hornThickeningHomEquiv h₀ h₁ D F ≫ CategoryTheory.simplicialNerveFunctor.{u, u}.map H := by
  apply SSet.horn.hom_ext'
  intro j hj
  change SSet.horn.ι i j hj ≫ hornThickeningToNerve (F ≫ H) =
    SSet.horn.ι i j hj ≫ hornThickeningToNerve F ≫
      CategoryTheory.simplicialNerveFunctor.{u, u}.map H
  dsimp only [hornThickeningToNerve]
  rw [SSet.horn.IsCompatible.ι_desc, ← Category.assoc, SSet.horn.IsCompatible.ι_desc]
  apply SSet.yonedaEquiv.injective
  have hL : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (show (CategoryTheory.simplicialNerveFunctor.{u, u}.obj E) _⦋n + 1⦌ from
        (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom (F ≫ H)))) =
      (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom (F ≫ H)) :=
    Equiv.apply_symm_apply _ _
  have hR1 : SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm
        (show (CategoryTheory.simplicialNerveFunctor.{u, u}.obj D) _⦋n + 1⦌ from
          (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom F)) ≫
        CategoryTheory.simplicialNerveFunctor.{u, u}.map H) =
      ((CategoryTheory.simplicialNerveFunctor.{u, u}.map H).app (op ⦋n + 1⦌))
        (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
          (show (CategoryTheory.simplicialNerveFunctor.{u, u}.obj D) _⦋n + 1⦌ from
            (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom F)))) :=
    SSet.yonedaEquiv_comp _ _
  have hR2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (show (CategoryTheory.simplicialNerveFunctor.{u, u}.obj D) _⦋n + 1⦌ from
        (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom F))) =
      (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom F) :=
    Equiv.apply_symm_apply _ _
  have hR3 : ((CategoryTheory.simplicialNerveFunctor.{u, u}.map H).app (op ⦋n + 1⦌))
      ((TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom F)) =
      ((TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom F)).comp SSet.{u}
        (functorOfHom H) :=
    simplicialNerveMap_app (C := ForgetEnrichment SSet.{u} D) (D := ForgetEnrichment SSet.{u} E)
      H (op ⦋n + 1⦌) ((TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom F))
  refine hL.trans (Eq.trans ?_ (hR1.trans ((congrArg _ hR2).trans hR3)).symm)
  exact (congrArg ((TauCeti.HornThickening.δ j hj).comp SSet.{u} ·)
    (functorOfHom_comp F H)).trans (EnrichedFunctor.comp_assoc (V := SSet.{u}) _ _ _)

/-- For every inner horn `Λ[n + 2, i]` (`0 < i < n + 2`), its rigidification is canonically
isomorphic to `TauCeti.HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩`. -/
noncomputable def rigidificationHornIso (n : ℕ) (i : Fin (n + 3))
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    rigidification.{u}.obj (Λ[n + 2, i] : SSet.{u}) ≅
      EnrichedCat.of SSet.{u} (TauCeti.HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩) := by
  let H := EnrichedCat.of SSet.{u} (TauCeti.HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩)
  let R := rigidification.{u}.obj (Λ[n + 2, i] : SSet.{u})
  let e (D : EnrichedCat.{u, u + 1, u} SSet.{u}) : (H ⟶ D) ≃ (R ⟶ D) :=
    (hornThickeningHomEquiv h₀ h₁ D).trans (rigidificationAdj.{u}.homEquiv _ D).symm
  have he_nat {D E : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : H ⟶ D) (G : D ⟶ E) :
      e E (F ≫ G) = e D F ≫ G := by
    dsimp only [e, Equiv.trans_apply]
    rw [hornThickeningHomEquiv_naturality h₀ h₁ F G,
      ← Adjunction.homEquiv_naturality_right_symm]
  exact
    { hom := e H (𝟙 H)
      inv := (e R).symm (𝟙 R)
      hom_inv_id := by
        rw [← he_nat, Category.id_comp, Equiv.apply_symm_apply]
      inv_hom_id := by
        apply (e H).injective
        rw [he_nat, Equiv.apply_symm_apply, Category.id_comp] }

/-- The isomorphism `rigidificationHornIso` intertwines `rigidification.map Λ[n + 2, i].ι` with
`hornThickeningIncl`. -/
@[reassoc]
lemma rigidificationHornIso_comp_ι (n : ℕ) (i : Fin (n + 3))
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    (rigidificationHornIso.{u} n i h₀ h₁).hom ≫
        hornThickeningIncl (ULift.{u} (Fin (n + 3))) ⟨i⟩ =
      rigidification.{u}.map (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫
        (rigidificationStdSimplexIso.{u} (n + 2)).hom := by
  let H := EnrichedCat.of SSet.{u} (TauCeti.HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩)
  let T := simplicialThickeningCosimplicial.{u}.obj ⦋n + 2⦌
  let ιH : H ⟶ T := hornThickeningIncl (ULift.{u} (Fin (n + 3))) ⟨i⟩
  apply (rigidificationAdj.{u}.homEquiv (Λ[n + 2, i] : SSet.{u}) T).injective
  have hL : (rigidificationAdj.{u}.homEquiv (Λ[n + 2, i] : SSet.{u}) T)
      ((rigidificationHornIso.{u} n i h₀ h₁).hom ≫ ιH) =
      hornThickeningHomEquiv h₀ h₁ T ιH := by
    change (rigidificationAdj.{u}.homEquiv (Λ[n + 2, i] : SSet.{u}) T)
      ((rigidificationAdj.{u}.homEquiv (Λ[n + 2, i] : SSet.{u}) H).symm
        (hornThickeningHomEquiv h₀ h₁ H (𝟙 H)) ≫ ιH) = _
    rw [← Adjunction.homEquiv_naturality_right_symm, Equiv.apply_symm_apply,
      ← hornThickeningHomEquiv_naturality, Category.id_comp]
  have hR0 : (rigidificationAdj.{u}.homEquiv (Λ[n + 2, i] : SSet.{u}) T)
      (rigidification.{u}.map Λ[n + 2, i].ι ≫ (rigidificationStdSimplexIso.{u} (n + 2)).hom) =
      Λ[n + 2, i].ι ≫
        rigidificationAdj.{u}.homEquiv Δ[n + 2] T (rigidificationStdSimplexIso.{u} (n + 2)).hom :=
    Adjunction.homEquiv_naturality_left _ _ _
  refine hL.trans (Eq.trans ?_ hR0.symm)
  apply SSet.horn.hom_ext'
  intro j hj
  change SSet.horn.ι i j hj ≫ hornThickeningToNerve ιH = _
  dsimp only [hornThickeningToNerve]
  rw [SSet.horn.IsCompatible.ι_desc, ← Category.assoc, SSet.horn.ι_ι]
  apply SSet.yonedaEquiv.injective
  have hL1 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (show (CategoryTheory.simplicialNerveFunctor.{u, u}.obj T) _⦋n + 1⦌ from
        (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom ιH))) =
      (TauCeti.HornThickening.δ j hj).comp SSet.{u} (functorOfHom ιH) :=
    Equiv.apply_symm_apply _ _
  have hR : SSet.stdSimplex.δ j ≫
      rigidificationAdj.{u}.homEquiv Δ[n + 2] T (rigidificationStdSimplexIso.{u} (n + 2)).hom =
      rigidificationAdj.{u}.homEquiv Δ[n + 1] T
        (rigidification.{u}.map (SSet.stdSimplex.map (SimplexCategory.δ j)) ≫
          (rigidificationStdSimplexIso.{u} (n + 2)).hom) :=
    (Adjunction.homEquiv_naturality_left _ _ _).symm
  have hR1 : SSet.yonedaEquiv
      (SSet.stdSimplex.δ j ≫
        rigidificationAdj.{u}.homEquiv Δ[n + 2] T (rigidificationStdSimplexIso.{u} (n + 2)).hom) =
      toSimplicialNerveSimplex
        (simplicialThickeningCosimplicial.{u}.map (SimplexCategory.δ j)) := by
    rw [hR, yonedaEquiv_rigidificationAdj_homEquiv, rigidification_map_stdSimplex_comp_iso,
      Iso.inv_hom_id_assoc]
  refine hL1.trans (Eq.trans ?_ hR1.symm)
  exact TauCeti.HornThickening.δ_comp_ι j hj

/-- For every inner horn `Λ[n + 2, i]` (`0 < i < n + 2`), the rigidified inner horn inclusion
`rigidification.map Λ[n + 2, i].ι` is a pushout of
`twoObjCatFunctor.map (TauCeti.hornPaths ⊥ ⊤ ⟨i⟩).ι`. -/
theorem isPushout_rigidification_innerHorn (n : ℕ) (i : Fin (n + 3))
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    IsPushout
      (twoObjCatFunctor.map (TauCeti.hornPaths (⊥ : ULift.{u} (Fin (n + 3))) ⊤ (ULift.up i)).ι)
      (SubThickening.fromTwoObjCat (containsInteriorComp_hornPaths (ULift.up i)) ≫
        (hornThickeningIsoSubThickening (ULift.up i)).inv ≫
          (rigidificationHornIso.{u} n i h₀ h₁).inv)
      ((twoObjCatFunctor.mapIso
        (SSet.Subcomplex.topIso
          (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (n + 3))) ⟶[SSet.{u}]
            SimplicialThickening.mk (⊤ : ULift.{u} (Fin (n + 3)))))).inv ≫
        SubThickening.fromTwoObjCat containsInteriorComp_top ≫
        SubThickening.isoTop.hom ≫ (rigidificationStdSimplexIso.{u} (n + 2)).inv)
      (rigidification.{u}.map (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) := by
  let eT : rigidification.{u}.obj Δ[n + 2] ≅
      EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 3)))) :=
    rigidificationStdSimplexIso.{u} (n + 2)
  have hpush := isPushout_hornThickening_ι (ULift.up.{u} i)
  refine hpush.of_iso (Iso.refl _) (Iso.refl _)
    (rigidificationHornIso.{u} n i h₀ h₁).symm eT.symm
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.assoc])
    (by simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.assoc]; rfl) ?_
  change hornThickeningIncl (ULift.{u} (Fin (n + 3))) (ULift.up i) ≫ eT.inv =
    (rigidificationHornIso.{u} n i h₀ h₁).inv ≫ rigidification.{u}.map Λ[n + 2, i].ι
  rw [Iso.comp_inv_eq, Category.assoc]
  have hι : (rigidificationHornIso.{u} n i h₀ h₁).hom ≫
      hornThickeningIncl (ULift.{u} (Fin (n + 3))) (ULift.up i) =
      rigidification.{u}.map (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ eT.hom :=
    rigidificationHornIso_comp_ι n i h₀ h₁
  rw [← hι, Iso.inv_hom_id_assoc]

end InnerHorns

end CategoryTheory.EnrichedCat
