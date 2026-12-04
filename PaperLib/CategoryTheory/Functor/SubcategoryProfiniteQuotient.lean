module

public import PaperLib.CategoryTheory.Functor.SubcategoryQuotient
public import Mathlib.Topology.Category.Profinite.Limits

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Subcategory-Detected Quotient Presheaves on Profinite Presheaves

Given an arbitrary category $\mathcal{C}$ and an object property $\mathcal{D}$ on $\mathcal{C}$,
this module constructs the profinite $\mathcal{D}$-detected quotient presheaf endofunctor
$\beta_{\mathcal{D}}^{\mathrm{prof}}$ on `Cᵒᵖ ⥤ Profinite.{w}` without any smallness assumptions on
$\mathcal{C}$ or $\mathcal{D}$. Equipping each section quotient $F(X) / {\sim_{\mathcal{D}, F, X}}$
with the quotient topology, continuous evaluation maps into the Hausdorff totally disconnected
spaces $F(Y)$ ($Y \in \mathcal{D}$) witness that the quotient is compact, Hausdorff, and totally
disconnected. We establish natural compatibility with `forget Profinite.{w}` intertwining
$\beta_{\mathcal{D}}^{\mathrm{prof}}$ and `CategoryTheory.subcategoryPresheafQuotient`, singleton
probe characterization of monomorphisms in `Profinite.{w}`, epimorphic projection and restriction
agreement on $\mathcal{D}$, $\mathcal{D}$-separation and universal continuous descent, antitone
order comparisons and extremal object classes $\top$ and $\bot$, preservation of epimorphisms,
monomorphisms, discrete products, and finite products, monomorphism detection, and the profinite
walking-arrow `[Nontrivial]` witness on `Fin 2`.

## Main declarations

- `CategoryTheory.subcategoryProfiniteDetectSetoid`,
  `CategoryTheory.subcategoryProfiniteEvalMap`,
  `CategoryTheory.instT2SpaceSubcategoryProfiniteQuotient`,
  `CategoryTheory.instTotallyDisconnectedSubcategoryProfiniteQuotient`:
  $\mathcal{D}$-detected equivalence relation on profinite presheaf sections, continuous evaluation
  maps, and compact Hausdorff totally disconnected quotient topology.
- `CategoryTheory.subcategoryProfinitePresheafQuotientObj`,
  `CategoryTheory.subcategoryProfinitePresheafQuotient`,
  `CategoryTheory.toSubcategoryProfinitePresheafQuotient`,
  `CategoryTheory.subcategoryProfinitePresheafQuotientForgetIso`:
  profinite quotient presheaf, quotient endofunctor, canonical projection natural transformation,
  and compatibility isomorphism with `forget Profinite.{w}`.
- `CategoryTheory.mono_profinite_iff_injective`,
  `CategoryTheory.IsSubcategoryProfiniteSeparated`,
  `CategoryTheory.descSubcategoryProfinitePresheafQuotient`,
  `CategoryTheory.subcategoryProfinitePresheafQuotientOfLE`,
  `CategoryTheory.subcategoryProfinitePresheafQuotientTopIso`:
  singleton-probe monomorphism criterion, profinite $\mathcal{D}$-separation, universal continuous
  descent, antitone comparisons, and top isomorphism.
- `CategoryTheory.instPreservesEpimorphismsSubcategoryProfinitePresheafQuotient`,
  `CategoryTheory.instPreservesMonomorphismsSubcategoryProfinitePresheafQuotient`,
  `CategoryTheory.instPreservesDiscreteProductsSubcategoryProfiniteQuotient`,
  `CategoryTheory.instPreservesFiniteProductsSubcategoryProfinitePresheafQuotient`,
  `CategoryTheory.mono_subcategoryProfinitePresheafQuotient_map_iff`:
  exactness, product preservation, and monomorphism detection on `Cᵒᵖ ⥤ Profinite.{w}`.
- `CategoryTheory.finTwoCollapseProfinitePresheaf`,
  `CategoryTheory.not_isSubcategoryProfiniteSeparated_finTwoCollapseProfinite`,
  `CategoryTheory.instNontrivialProfiniteQuotientFinTwoCollapse`,
  `CategoryTheory.isSubcategoryProfiniteSeparated_quotient_finTwoCollapse`:
  profinite `[Nontrivial]` walking-arrow witnesses.
-/

@[expose] public section

section ProfiniteSubcategoryPresheafQuotient

open CategoryTheory CompHausLike Limits Opposite

universe w' w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- For an object property `D` on `C`, a profinite-valued presheaf `F : Cᵒᵖ ⥤ Profinite.{w}`,
and `X : C`, the `D`-detected equivalence relation directly on the profinite space
`F.obj (op X)`. -/
@[instance_reducible]
def subcategoryProfiniteDetectSetoid (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) (X : C) :
    Setoid (F.obj (op X)) where
  r x y := ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y
  iseqv := ⟨fun _ _ _ _ ↦ rfl, fun h _ hY u ↦ (h hY u).symm,
    fun h₁ h₂ _ hY u ↦ (h₁ hY u).trans (h₂ hY u)⟩

/-- Definitional unfolding of `subcategoryProfiniteDetectSetoid`. -/
lemma subcategoryProfiniteDetectSetoid_def (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w})
    (X : C) : subcategoryProfiniteDetectSetoid D F X =
      { r := fun x y ↦ ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y
        iseqv := (subcategoryProfiniteDetectSetoid D F X).iseqv } := rfl

/-- Equivalence unfolding the relation of `subcategoryProfiniteDetectSetoid D F X`. -/
lemma subcategoryProfiniteDetectSetoid_rel_iff (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w})
    (X : C) (x y : F.obj (op X)) : (subcategoryProfiniteDetectSetoid D F X).r x y ↔
      ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y := Iff.rfl

/-- Equality of quotient classes modulo `subcategoryProfiniteDetectSetoid D F X` is agreement
along all morphisms from objects satisfying `D`. -/
lemma quotient_subcategoryProfiniteDetectSetoid_eq_iff (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) (X : C) (x y : F.obj (op X)) :
    Quotient.mk (subcategoryProfiniteDetectSetoid D F X) x =
      Quotient.mk (subcategoryProfiniteDetectSetoid D F X) y ↔
      ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y :=
  Quotient.eq (r := subcategoryProfiniteDetectSetoid D F X)

/-- Profinite presheaf restriction along `f : X' ⟶ X` respects the `D`-detected equivalence
relation. -/
lemma subcategoryProfiniteDetectSetoid_map {D : ObjectProperty C} {F : Cᵒᵖ ⥤ Profinite.{w}}
    {X X' : C} (f : X' ⟶ X) {x y : F.obj (op X)}
    (h : (subcategoryProfiniteDetectSetoid D F X).r x y) :
    (subcategoryProfiniteDetectSetoid D F X').r (F.map f.op x) (F.map f.op y) :=
  fun _ hY u ↦ by simpa [op_comp, Functor.map_comp_apply] using h hY (u ≫ f)

/-- Every morphism `η : F ⟶ G` of profinite presheaves respects the `D`-detected equivalence
relation. -/
lemma subcategoryProfiniteDetectSetoid_natTrans {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) {X : C} {x y : F.obj (op X)}
    (h : (subcategoryProfiniteDetectSetoid D F X).r x y) :
    (subcategoryProfiniteDetectSetoid D G X).r (η.app (op X) x) (η.app (op X) y) := by
  intro Y hY u
  have hx := ConcreteCategory.congr_hom (η.naturality u.op) x
  have hy := ConcreteCategory.congr_hom (η.naturality u.op) y
  simp only [ConcreteCategory.comp_apply] at hx hy
  rw [← hx, ← hy, h hY u]

/-- Compactness of the quotient space `Quotient (subcategoryProfiniteDetectSetoid D F X)`. -/
theorem compactSpace_subcategoryProfiniteQuotient (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) (X : C) :
    CompactSpace (Quotient (subcategoryProfiniteDetectSetoid D F X)) := inferInstance

/-- For `Y` satisfying `D Y` and `u : Y ⟶ X`, `F.map u.op` descends to a continuous evaluation
map from `Quotient (subcategoryProfiniteDetectSetoid D F X)` to `F.obj (op Y)`. -/
def subcategoryProfiniteEvalMap {D : ObjectProperty C} (F : Cᵒᵖ ⥤ Profinite.{w}) {X Y : C}
    (hY : D Y) (u : Y ⟶ X) :
    C(Quotient (subcategoryProfiniteDetectSetoid D F X), F.obj (op Y)) where
  toFun := Quotient.lift (F.map u.op) fun _ _ h ↦ h hY u
  continuous_toFun := Continuous.quotient_lift (F.map u.op).hom.hom.continuous _

/-- Definitional unfolding of `subcategoryProfiniteEvalMap`. -/
lemma subcategoryProfiniteEvalMap_def {D : ObjectProperty C} (F : Cᵒᵖ ⥤ Profinite.{w}) {X Y : C}
    (hY : D Y) (u : Y ⟶ X) :
    subcategoryProfiniteEvalMap F hY u =
      { toFun := Quotient.lift (F.map u.op) fun _ _ h ↦ h hY u
        continuous_toFun := (subcategoryProfiniteEvalMap F hY u).continuous_toFun } := rfl

/-- Evaluating `subcategoryProfiniteEvalMap F hY u` on a quotient class `[x]` gives
`F.map u.op x`. -/
@[simp, grind =]
lemma subcategoryProfiniteEvalMap_mk {D : ObjectProperty C} (F : Cᵒᵖ ⥤ Profinite.{w}) {X Y : C}
    (hY : D Y) (u : Y ⟶ X) (x : F.obj (op X)) : subcategoryProfiniteEvalMap F hY u
      (Quotient.mk (subcategoryProfiniteDetectSetoid D F X) x) = F.map u.op x := rfl

/-- The quotient space `Quotient (subcategoryProfiniteDetectSetoid D F X)` is Hausdorff,
separated by pulling back disjoint open neighborhoods along `subcategoryProfiniteEvalMap`. -/
instance instT2SpaceSubcategoryProfiniteQuotient (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) (X : C) :
    T2Space (Quotient (subcategoryProfiniteDetectSetoid D F X)) := by
  refine T2Space.mk fun a b ↦ Quotient.inductionOn₂ a b fun x y hne ↦ ?_
  have hnot : ¬ ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y := fun h ↦
    hne ((quotient_subcategoryProfiniteDetectSetoid_eq_iff D F X x y).mpr h)
  push Not at hnot
  obtain ⟨Y, hY, u, hu⟩ := hnot
  let e := subcategoryProfiniteEvalMap F hY u
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hu
  exact ⟨e ⁻¹' U, e ⁻¹' V, hU.preimage e.continuous, hV.preimage e.continuous,
    hxU, hyV, hUV.preimage e⟩

/-- The quotient space `Quotient (subcategoryProfiniteDetectSetoid D F X)` is totally
disconnected, since continuous images of preconnected subsets in each `F.obj (op Y)` are
subsingletons. -/
instance instTotallyDisconnectedSubcategoryProfiniteQuotient
    (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) (X : C) :
    TotallyDisconnectedSpace (Quotient (subcategoryProfiniteDetectSetoid D F X)) := by
  refine TotallyDisconnectedSpace.mk fun s _ hs a ha b hb ↦ ?_
  revert ha hb
  refine Quotient.inductionOn₂ a b fun x y hx hy ↦ ?_
  refine (quotient_subcategoryProfiniteDetectSetoid_eq_iff D F X x y).mpr fun Y hY u ↦ ?_
  let e := subcategoryProfiniteEvalMap F hY u
  exact (hs.image e e.continuous.continuousOn).subsingleton ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩

/-- The profinite quotient presheaf
$\beta_D^{\mathrm{prof}} F : \mathcal{C}^{\mathrm{op}} \to \mathbf{Profinite}$. -/
@[implicit_reducible]
def subcategoryProfinitePresheafQuotientObj (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) :
    Cᵒᵖ ⥤ Profinite.{w} where
  obj X := Profinite.of (Quotient (subcategoryProfiniteDetectSetoid D F (unop X)))
  map {_ X'} f := CompHausLike.ofHom _
    { toFun := Quotient.lift
        (fun x ↦ Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X')) (F.map f x))
        (fun _ _ h ↦ Quotient.sound (subcategoryProfiniteDetectSetoid_map f.unop h))
      continuous_toFun := Continuous.quotient_lift
        (continuous_coinduced_rng.comp (F.map f).hom.hom.continuous) _ }
  map_id _ := by
    ext q; exact Quotient.inductionOn q fun x ↦
      congrArg (Quotient.mk _) (ConcreteCategory.congr_hom (F.map_id _) x)
  map_comp f g := by
    ext q; exact Quotient.inductionOn q fun x ↦
      congrArg (Quotient.mk _) (ConcreteCategory.congr_hom (F.map_comp f g) x)

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientObj`. -/
lemma subcategoryProfinitePresheafQuotientObj_def (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    subcategoryProfinitePresheafQuotientObj D F =
      { obj := fun X ↦ Profinite.of (Quotient (subcategoryProfiniteDetectSetoid D F (unop X)))
        map := (subcategoryProfinitePresheafQuotientObj D F).map
        map_id := (subcategoryProfinitePresheafQuotientObj D F).map_id
        map_comp := (subcategoryProfinitePresheafQuotientObj D F).map_comp } := rfl

/-- Component $\pi_{D, F}^{\mathrm{prof}} : F \to \beta_D^{\mathrm{prof}} F$ of the canonical
profinite quotient projection. -/
@[implicit_reducible]
def toSubcategoryProfinitePresheafQuotientApp (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) :
    F ⟶ subcategoryProfinitePresheafQuotientObj D F where
  app X := CompHausLike.ofHom _
    { toFun := Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X))
      continuous_toFun := continuous_coinduced_rng }
  naturality _ _ _ := rfl

/-- Definitional unfolding of `toSubcategoryProfinitePresheafQuotientApp`. -/
lemma toSubcategoryProfinitePresheafQuotientApp_def (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    toSubcategoryProfinitePresheafQuotientApp D F =
      { app := fun X ↦ CompHausLike.ofHom _
          { toFun := Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X))
            continuous_toFun := continuous_coinduced_rng }
        naturality := fun _ _ _ ↦ rfl } := rfl

/-- The profinite quotient endofunctor $\beta_D^{\mathrm{prof}}$ on `Cᵒᵖ ⥤ Profinite.{w}`. -/
@[implicit_reducible]
def subcategoryProfinitePresheafQuotient (D : ObjectProperty C) :
    (Cᵒᵖ ⥤ Profinite.{w}) ⥤ (Cᵒᵖ ⥤ Profinite.{w}) where
  obj F := subcategoryProfinitePresheafQuotientObj D F
  map {_ G} η :=
    { app := fun X ↦ CompHausLike.ofHom _
        { toFun := Quotient.lift
            (fun x ↦ Quotient.mk (subcategoryProfiniteDetectSetoid D G (unop X)) (η.app X x))
            (fun _ _ h ↦ Quotient.sound (subcategoryProfiniteDetectSetoid_natTrans η h))
          continuous_toFun := Continuous.quotient_lift
            (continuous_coinduced_rng.comp (η.app X).hom.hom.continuous) _ }
      naturality := fun {_ X'} f ↦ by
        ext q
        refine Quotient.inductionOn q fun x ↦ ?_
        have hnat := ConcreteCategory.congr_hom (η.naturality f) x
        simp only [ConcreteCategory.comp_apply] at hnat
        exact congrArg (Quotient.mk (subcategoryProfiniteDetectSetoid D G (unop X'))) hnat }
  map_id _ := by ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl
  map_comp _ _ := by ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotient`. -/
lemma subcategoryProfinitePresheafQuotient_def (D : ObjectProperty C) :
    (subcategoryProfinitePresheafQuotient D : (Cᵒᵖ ⥤ Profinite.{w}) ⥤ (Cᵒᵖ ⥤ Profinite.{w})) =
      { obj := subcategoryProfinitePresheafQuotientObj D
        map := (subcategoryProfinitePresheafQuotient D).map
        map_id := (subcategoryProfinitePresheafQuotient D).map_id
        map_comp := (subcategoryProfinitePresheafQuotient D).map_comp } := rfl

/-- Object action of `subcategoryProfinitePresheafQuotient D` on a profinite presheaf `F`. -/
lemma subcategoryProfinitePresheafQuotient_obj (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotient D).obj F =
      subcategoryProfinitePresheafQuotientObj D F := rfl

/-- The canonical projection natural transformation
$\pi_D^{\mathrm{prof}} : \mathrm{Id} \Rightarrow \beta_D^{\mathrm{prof}}$ on
`Cᵒᵖ ⥤ Profinite.{w}`. -/
@[implicit_reducible]
def toSubcategoryProfinitePresheafQuotient (D : ObjectProperty C) :
    𝟭 (Cᵒᵖ ⥤ Profinite.{w}) ⟶ subcategoryProfinitePresheafQuotient D where
  app F := toSubcategoryProfinitePresheafQuotientApp D F
  naturality _ _ _ := rfl

/-- Definitional unfolding of `toSubcategoryProfinitePresheafQuotient`. -/
lemma toSubcategoryProfinitePresheafQuotient_def (D : ObjectProperty C) :
    (toSubcategoryProfinitePresheafQuotient D :
      𝟭 (Cᵒᵖ ⥤ Profinite.{w}) ⟶ subcategoryProfinitePresheafQuotient D) =
      { app := toSubcategoryProfinitePresheafQuotientApp D, naturality := fun _ _ _ ↦ rfl } := rfl

/-- Component of `toSubcategoryProfinitePresheafQuotient D` at a profinite presheaf `F`. -/
@[simp, grind =]
lemma toSubcategoryProfinitePresheafQuotient_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) : (toSubcategoryProfinitePresheafQuotient D).app F =
      toSubcategoryProfinitePresheafQuotientApp D F := rfl

/-- Pointwise action of `toSubcategoryProfinitePresheafQuotientApp D F` on sections. -/
@[simp, grind =]
lemma toSubcategoryProfinitePresheafQuotientApp_app_apply (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) (X : Cᵒᵖ) (x : F.obj X) :
    ((toSubcategoryProfinitePresheafQuotientApp D F).app X) x =
      Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x := rfl

/-- Pointwise action of `(toSubcategoryProfinitePresheafQuotient D).app F` on sections. -/
lemma toSubcategoryProfinitePresheafQuotient_app_app_apply (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) (X : Cᵒᵖ) (x : F.obj X) :
    (((toSubcategoryProfinitePresheafQuotient D).app F).app X) x =
      Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x := rfl

/-- Functorial action of `(subcategoryProfinitePresheafQuotient D).obj F` on a quotient class
`[x]`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotient_obj_map_mk (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) {X X' : Cᵒᵖ} (f : X ⟶ X') (x : F.obj X) :
    ((subcategoryProfinitePresheafQuotient D).obj F).map f
      (Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X')) (F.map f x) := rfl

/-- Componentwise action of `(subcategoryProfinitePresheafQuotient D).map η` on a quotient
class `[x]`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotient_map_app_mk (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) (X : Cᵒᵖ) (x : F.obj X) :
    (((subcategoryProfinitePresheafQuotient D).map η).app X)
      (Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid D G (unop X)) (η.app X x) := rfl

/-- Natural isomorphism identifying the underlying set-valued presheaf of
`(subcategoryProfinitePresheafQuotient D).obj F` with
`(subcategoryPresheafQuotient D).obj (F ⋙ forget Profinite)`. -/
@[implicit_reducible, simps]
def subcategoryProfinitePresheafQuotientObjForgetIso (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotient D).obj F ⋙ forget Profinite.{w} ≅
      (subcategoryPresheafQuotient D).obj (F ⋙ forget Profinite.{w}) where
  hom :=
    { app := fun X ↦ TypeCat.ofHom <| Quotient.lift
        (fun x ↦ Quotient.mk (subcategoryDetectSetoid D (F ⋙ forget Profinite.{w}) (unop X)) x)
        (fun _ _ h ↦ Quotient.sound <|
          (subcategoryDetectSetoid_rel_iff D (F ⋙ forget Profinite.{w}) (unop X) _ _).mpr
            ((subcategoryProfiniteDetectSetoid_rel_iff D F (unop X) _ _).mp h))
      naturality := fun _ _ _ ↦ by ext q; exact Quotient.inductionOn q fun _ ↦ rfl }
  inv :=
    { app := fun X ↦ TypeCat.ofHom <| Quotient.lift
        (fun x ↦ Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x)
        (fun _ _ h ↦ Quotient.sound <|
          (subcategoryProfiniteDetectSetoid_rel_iff D F (unop X) _ _).mpr
            ((subcategoryDetectSetoid_rel_iff D (F ⋙ forget Profinite.{w}) (unop X) _ _).mp h))
      naturality := fun _ _ _ ↦ by ext q; exact Quotient.inductionOn q fun _ ↦ rfl }
  hom_inv_id := by ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl
  inv_hom_id := by ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- Evaluating `(subcategoryProfinitePresheafQuotientObjForgetIso D F).hom` on a profinite quotient
class `[x]` sends it to the set-valued quotient class `[x]`. -/
@[grind =]
theorem subcategoryProfinitePresheafQuotientObjForgetIso_hom_app_mk (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) (X : Cᵒᵖ) (x : F.obj X) :
    ((subcategoryProfinitePresheafQuotientObjForgetIso D F).hom.app X)
      (Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x) =
      Quotient.mk (subcategoryDetectSetoid D (F ⋙ forget Profinite.{w}) (unop X)) x := by simp

/-- Evaluating `(subcategoryProfinitePresheafQuotientObjForgetIso D F).inv` on a set-valued
quotient class `[x]` sends it to the profinite quotient class `[x]`. -/
@[grind =]
theorem subcategoryProfinitePresheafQuotientObjForgetIso_inv_app_mk (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) (X : Cᵒᵖ) (x : (F ⋙ forget Profinite.{w}).obj X) :
    ((subcategoryProfinitePresheafQuotientObjForgetIso D F).inv.app X)
      (Quotient.mk (subcategoryDetectSetoid D (F ⋙ forget Profinite.{w}) (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x := by simp

/-- Compatibility natural isomorphism between `subcategoryProfinitePresheafQuotient D` and
`subcategoryPresheafQuotient D` along `forget Profinite`. -/
@[implicit_reducible]
def subcategoryProfinitePresheafQuotientForgetIso (D : ObjectProperty C) :
    subcategoryProfinitePresheafQuotient D ⋙
      (Functor.whiskeringRight Cᵒᵖ Profinite.{w} (Type w)).obj (forget Profinite.{w}) ≅
      (Functor.whiskeringRight Cᵒᵖ Profinite.{w} (Type w)).obj (forget Profinite.{w}) ⋙
      subcategoryPresheafQuotient D :=
  NatIso.ofComponents (subcategoryProfinitePresheafQuotientObjForgetIso D) fun _ ↦ by
    ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientForgetIso`. -/
lemma subcategoryProfinitePresheafQuotientForgetIso_def (D : ObjectProperty C) :
    subcategoryProfinitePresheafQuotientForgetIso D =
      NatIso.ofComponents (subcategoryProfinitePresheafQuotientObjForgetIso D) fun _ ↦ by
        ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl := rfl

/-- Forward component of `subcategoryProfinitePresheafQuotientForgetIso D` at `F`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientForgetIso_hom_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) : (subcategoryProfinitePresheafQuotientForgetIso D).hom.app F =
      (subcategoryProfinitePresheafQuotientObjForgetIso D F).hom := rfl

/-- Inverse component of `subcategoryProfinitePresheafQuotientForgetIso D` at `F`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientForgetIso_inv_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) : (subcategoryProfinitePresheafQuotientForgetIso D).inv.app F =
      (subcategoryProfinitePresheafQuotientObjForgetIso D F).inv := rfl

/-- Singleton profinite probe morphism `Profinite.of PUnit.{w + 1} ⟶ Z` selecting a point
`z : Z`. -/
def profiniteConstPUnitHom (Z : Profinite.{w}) (z : Z) : Profinite.of PUnit.{w + 1} ⟶ Z :=
  CompHausLike.ofHom _ ⟨fun _ ↦ z, continuous_const⟩

/-- Definitional unfolding of `profiniteConstPUnitHom`. -/
lemma profiniteConstPUnitHom_def (Z : Profinite.{w}) (z : Z) :
    profiniteConstPUnitHom Z z = CompHausLike.ofHom _ ⟨fun _ ↦ z, continuous_const⟩ := rfl

/-- Evaluating `profiniteConstPUnitHom Z z` at any point of `PUnit` yields `z`. -/
@[simp, grind =]
lemma profiniteConstPUnitHom_apply (Z : Profinite.{w}) (z : Z) (u : PUnit.{w + 1}) :
    profiniteConstPUnitHom Z z u = z := rfl

/-- Elementary singleton-probe characterization of monomorphisms in `Profinite.{w}`: `f : X ⟶ Y`
is a monomorphism if and only if it is injective, proved in the forward direction by testing on
`profiniteConstPUnitHom`. -/
theorem mono_profinite_iff_injective {X Y : Profinite.{w}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hfx ↦ ?_, (CompHausLike.mono_iff_injective f).mpr⟩
  have hcomp : profiniteConstPUnitHom X x₁ ≫ f = profiniteConstPUnitHom X x₂ ≫ f := by
    ext; exact hfx
  exact ConcreteCategory.congr_hom ((cancel_mono f).mp hcomp) PUnit.unit

/-- A morphism `η : F ⟶ G` in `Cᵒᵖ ⥤ Profinite.{w}` is a monomorphism if and only if each
component `η.app X` is injective. -/
theorem mono_profinitePresheaf_iff_forall_injective {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) :
    Mono η ↔ ∀ X : Cᵒᵖ, Function.Injective (η.app X) := by
  rw [NatTrans.mono_iff_mono_app]
  exact forall_congr' fun X ↦ mono_profinite_iff_injective (η.app X)

/-- A morphism `η : F ⟶ G` in `Cᵒᵖ ⥤ Profinite.{w}` is an epimorphism if and only if each
component `η.app X` is surjective. -/
theorem epi_profinitePresheaf_iff_forall_surjective {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) :
    Epi η ↔ ∀ X : Cᵒᵖ, Function.Surjective (η.app X) := by
  rw [NatTrans.epi_iff_epi_app]
  exact forall_congr' fun X ↦ Profinite.epi_iff_surjective (η.app X)

/-- At every object `X : Cᵒᵖ`, `(((toSubcategoryProfinitePresheafQuotient D).app F).app X)` is
surjective. -/
theorem surjective_toSubcategoryProfinitePresheafQuotient_app_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) (X : Cᵒᵖ) :
    Function.Surjective (((toSubcategoryProfinitePresheafQuotient D).app F).app X) :=
  Quotient.mk_surjective

/-- `toSubcategoryProfinitePresheafQuotientApp D F` is an epimorphism in `Cᵒᵖ ⥤ Profinite.{w}`. -/
instance instEpiToSubcategoryProfinitePresheafQuotientApp (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) : Epi (toSubcategoryProfinitePresheafQuotientApp D F) :=
  (epi_profinitePresheaf_iff_forall_surjective _).mpr
    (surjective_toSubcategoryProfinitePresheafQuotient_app_app D F)

/-- `(toSubcategoryProfinitePresheafQuotient D).app F` is an epimorphism in
`Cᵒᵖ ⥤ Profinite.{w}`. -/
theorem epi_toSubcategoryProfinitePresheafQuotient_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) : Epi ((toSubcategoryProfinitePresheafQuotient D).app F) :=
  instEpiToSubcategoryProfinitePresheafQuotientApp D F

/-- `toSubcategoryProfinitePresheafQuotient D` is an epimorphism of endofunctors. -/
instance instEpiToSubcategoryProfinitePresheafQuotient (D : ObjectProperty C) :
    Epi (toSubcategoryProfinitePresheafQuotient D) :=
  (NatTrans.epi_iff_epi_app _).mpr fun F ↦ epi_toSubcategoryProfinitePresheafQuotient_app D F

/-- On any object `Y : C` satisfying `D Y`, the canonical profinite projection is bijective. -/
theorem bijective_toSubcategoryProfinitePresheafQuotient_app_app_of_prop {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Profinite.{w}) {Y : C} (hY : D Y) :
    Function.Bijective (((toSubcategoryProfinitePresheafQuotient D).app F).app (op Y)) :=
  ⟨fun x y hxy ↦ by
    simpa using (quotient_subcategoryProfiniteDetectSetoid_eq_iff D F Y x y).mp hxy hY (𝟙 Y),
    Quotient.mk_surjective⟩

/-- On any object `Y : C` satisfying `D Y`, the canonical profinite projection component is an
isomorphism in `Profinite.{w}`. -/
lemma isIso_toSubcategoryProfinitePresheafQuotient_app_app_of_prop {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Profinite.{w}) {Y : C} (hY : D Y) :
    IsIso (((toSubcategoryProfinitePresheafQuotient D).app F).app (op Y)) := by
  have : IsIso ((forget Profinite.{w}).map
      (((toSubcategoryProfinitePresheafQuotient D).app F).app (op Y))) :=
    (isIso_iff_bijective _).mpr
      (bijective_toSubcategoryProfinitePresheafQuotient_app_app_of_prop F hY)
  exact isIso_of_reflects_iso _ (forget Profinite.{w})

/-- Restricting `toSubcategoryProfinitePresheafQuotientApp D F` along `D.ι.op` gives a natural
isomorphism in `D.FullSubcategoryᵒᵖ ⥤ Profinite.{w}`. -/
instance instIsIsoWhiskerLeftToSubcategoryProfinitePresheafQuotientApp (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    IsIso (Functor.whiskerLeft D.ι.op (toSubcategoryProfinitePresheafQuotientApp D F)) := by
  have : ∀ Y : D.FullSubcategoryᵒᵖ,
      IsIso ((Functor.whiskerLeft D.ι.op (toSubcategoryProfinitePresheafQuotientApp D F)).app Y) :=
    fun Y ↦ isIso_toSubcategoryProfinitePresheafQuotient_app_app_of_prop F (unop Y).property
  exact NatIso.isIso_of_isIso_app
    (Functor.whiskerLeft D.ι.op (toSubcategoryProfinitePresheafQuotientApp D F))

/-- Restricting `(toSubcategoryProfinitePresheafQuotient D).app F` along `D.ι.op` gives a
natural isomorphism. -/
theorem isIso_whiskerLeft_toSubcategoryProfinitePresheafQuotient_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    IsIso (Functor.whiskerLeft D.ι.op ((toSubcategoryProfinitePresheafQuotient D).app F)) :=
  instIsIsoWhiskerLeftToSubcategoryProfinitePresheafQuotientApp D F

/-- The canonical natural isomorphism
`D.ι.op ⋙ F ≅ D.ι.op ⋙ (subcategoryProfinitePresheafQuotient D).obj F`. -/
noncomputable def subcategoryProfinitePresheafQuotientRestrictIso (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    D.ι.op ⋙ F ≅ D.ι.op ⋙ (subcategoryProfinitePresheafQuotient D).obj F :=
  asIso (Functor.whiskerLeft D.ι.op (toSubcategoryProfinitePresheafQuotientApp D F))

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientRestrictIso`. -/
lemma subcategoryProfinitePresheafQuotientRestrictIso_def (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    subcategoryProfinitePresheafQuotientRestrictIso D F =
      asIso (Functor.whiskerLeft D.ι.op (toSubcategoryProfinitePresheafQuotientApp D F)) := rfl

/-- Forward morphism of `subcategoryProfinitePresheafQuotientRestrictIso D F`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientRestrictIso_hom (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    (subcategoryProfinitePresheafQuotientRestrictIso D F).hom =
      Functor.whiskerLeft D.ι.op (toSubcategoryProfinitePresheafQuotientApp D F) := rfl

/-- A profinite presheaf `F : Cᵒᵖ ⥤ Profinite.{w}` is `D`-separated if sections over any `X : C`
are uniquely determined by their restrictions along morphisms `u : Y ⟶ X` with `D Y`. -/
def IsSubcategoryProfiniteSeparated (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) : Prop :=
  ∀ (X : C) (x y : F.obj (op X)),
    (∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y) → x = y

/-- Definitional unfolding of `IsSubcategoryProfiniteSeparated`. -/
lemma isSubcategoryProfiniteSeparated_def (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated D F = ∀ (X : C) (x y : F.obj (op X)),
      (∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y) → x = y := rfl

/-- Equivalence unfolding `IsSubcategoryProfiniteSeparated D F`. -/
@[grind =]
lemma isSubcategoryProfiniteSeparated_iff (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated D F ↔ ∀ (X : C) (x y : F.obj (op X)),
      (∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y) → x = y := Iff.rfl

/-- `F` is `D`-separated in `Cᵒᵖ ⥤ Profinite.{w}` if and only if `F ⋙ forget Profinite.{w}` is
`D`-separated in `Cᵒᵖ ⥤ Type w`. -/
theorem isSubcategoryProfiniteSeparated_iff_forget (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated D F ↔ IsSubcategorySeparated D (F ⋙ forget Profinite.{w}) := by
  rw [isSubcategoryProfiniteSeparated_iff, isSubcategorySeparated_iff]
  rfl

/-- `F` is `D`-separated if and only if `(toSubcategoryProfinitePresheafQuotient D).app F` is a
natural isomorphism. -/
theorem isSubcategoryProfiniteSeparated_iff_isIso_toApp
    (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) : IsSubcategoryProfiniteSeparated D F ↔
      IsIso ((toSubcategoryProfinitePresheafQuotient D).app F) := by
  refine ⟨fun hF ↦ ?_, fun _ X x y hxy ↦ ?_⟩
  · rw [toSubcategoryProfinitePresheafQuotient_app]
    have : ∀ X : Cᵒᵖ, IsIso ((toSubcategoryProfinitePresheafQuotientApp D F).app X) := fun X ↦ by
      have : IsIso ((forget Profinite.{w}).map
          ((toSubcategoryProfinitePresheafQuotientApp D F).app X)) :=
        (isIso_iff_bijective _).mpr ⟨fun x y hxy ↦ hF (unop X) x y
          ((quotient_subcategoryProfiniteDetectSetoid_eq_iff D F (unop X) x y).mp hxy),
          Quotient.mk_surjective⟩
      exact isIso_of_reflects_iso _ (forget Profinite.{w})
    exact NatIso.isIso_of_isIso_app (toSubcategoryProfinitePresheafQuotientApp D F)
  · have hinj : Function.Injective
        (((toSubcategoryProfinitePresheafQuotient D).app F).app (op X)) :=
      ((isIso_iff_bijective ((forget Profinite.{w}).map
        (((toSubcategoryProfinitePresheafQuotient D).app F).app (op X)))).mp inferInstance).1
    exact hinj ((quotient_subcategoryProfiniteDetectSetoid_eq_iff D F X x y).mpr hxy)

/-- Every profinite quotient presheaf `(subcategoryProfinitePresheafQuotient D).obj F` is
`D`-separated. -/
theorem isSubcategoryProfiniteSeparated_quotient_obj
    (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated D ((subcategoryProfinitePresheafQuotient D).obj F) := by
  rw [isSubcategoryProfiniteSeparated_iff_forget]
  exact (isSubcategorySeparated_subcategoryPresheafQuotient_obj D
    (F ⋙ forget Profinite.{w})).of_iso (subcategoryProfinitePresheafQuotientObjForgetIso D F).symm

/-- Universal continuous descent of `η : F ⟶ G` into a `D`-separated profinite presheaf `G`. -/
def descSubcategoryProfinitePresheafQuotient {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Profinite.{w}}
    (η : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G) :
    (subcategoryProfinitePresheafQuotient D).obj F ⟶ G where
  app X := CompHausLike.ofHom _
    { toFun := Quotient.lift (η.app X) fun x y hxy ↦
        hG (unop X) (η.app X x) (η.app X y) (subcategoryProfiniteDetectSetoid_natTrans η hxy)
      continuous_toFun := Continuous.quotient_lift (η.app X).hom.hom.continuous _ }
  naturality {_ _} f := by
    ext q; exact Quotient.inductionOn q fun x ↦ ConcreteCategory.congr_hom (η.naturality f) x

/-- Definitional unfolding of `descSubcategoryProfinitePresheafQuotient`. -/
lemma descSubcategoryProfinitePresheafQuotient_def {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G) :
    descSubcategoryProfinitePresheafQuotient η hG =
      { app := fun X ↦ CompHausLike.ofHom _
          { toFun := Quotient.lift (η.app X) fun x y hxy ↦
              hG (unop X) (η.app X x) (η.app X y) (subcategoryProfiniteDetectSetoid_natTrans η hxy)
            continuous_toFun := Continuous.quotient_lift (η.app X).hom.hom.continuous _ }
        naturality := (descSubcategoryProfinitePresheafQuotient η hG).naturality } := rfl

/-- Evaluating `descSubcategoryProfinitePresheafQuotient η hG` on a quotient class `[x]` gives
`η.app X x`. -/
@[simp, grind =]
lemma descSubcategoryProfinitePresheafQuotient_app_mk {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G)
    (X : Cᵒᵖ) (x : F.obj X) :
    (descSubcategoryProfinitePresheafQuotient η hG).app X
      (Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x) = η.app X x := rfl

/-- Precomposing `descSubcategoryProfinitePresheafQuotient η hG` with
`toSubcategoryProfinitePresheafQuotientApp` recovers `η`. -/
@[reassoc (attr := simp)]
lemma toSubcategoryProfinitePresheafQuotientApp_comp_desc {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G) :
    toSubcategoryProfinitePresheafQuotientApp D F ≫
      descSubcategoryProfinitePresheafQuotient η hG = η := rfl

/-- Precomposing `descSubcategoryProfinitePresheafQuotient η hG` with
`(toSubcategoryProfinitePresheafQuotient D).app F` recovers `η`. -/
lemma toSubcategoryProfinitePresheafQuotient_comp_desc {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G) :
    (toSubcategoryProfinitePresheafQuotient D).app F ≫
      descSubcategoryProfinitePresheafQuotient η hG = η := rfl

/-- Uniqueness of universal continuous descent through
`(subcategoryProfinitePresheafQuotient D).obj F`. -/
theorem descSubcategoryProfinitePresheafQuotient_unique {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (η : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G)
    {ξ : (subcategoryProfinitePresheafQuotient D).obj F ⟶ G}
    (hξ : (toSubcategoryProfinitePresheafQuotient D).app F ≫ ξ = η) :
    ξ = descSubcategoryProfinitePresheafQuotient η hG :=
  (cancel_epi ((toSubcategoryProfinitePresheafQuotient D).app F)).mp
    (hξ.trans (toSubcategoryProfinitePresheafQuotient_comp_desc η hG).symm)

/-- Antitone comparison natural transformation
$\beta_{D_2}^{\mathrm{prof}} \Rightarrow \beta_{D_1}^{\mathrm{prof}}$ for $D_1 \le D_2$. -/
def subcategoryProfinitePresheafQuotientOfLE {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    subcategoryProfinitePresheafQuotient D₂ ⟶ subcategoryProfinitePresheafQuotient D₁ where
  app F := descSubcategoryProfinitePresheafQuotient
    (toSubcategoryProfinitePresheafQuotientApp D₁ F)
    (fun X x y hxy ↦ isSubcategoryProfiniteSeparated_quotient_obj D₁ F
      X x y fun _ hY u ↦ hxy (h _ hY) u)
  naturality _ _ _ := by ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientOfLE`. -/
lemma subcategoryProfinitePresheafQuotientOfLE_def {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    (subcategoryProfinitePresheafQuotientOfLE h :
      (subcategoryProfinitePresheafQuotient D₂ : (Cᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ _) =
      { app := fun F ↦ descSubcategoryProfinitePresheafQuotient
          (toSubcategoryProfinitePresheafQuotientApp D₁ F)
          (fun X x y hxy ↦ isSubcategoryProfiniteSeparated_quotient_obj D₁ F
            X x y fun _ hY u ↦ hxy (h _ hY) u)
        naturality := (subcategoryProfinitePresheafQuotientOfLE h).naturality } := rfl

/-- Pointwise action of `subcategoryProfinitePresheafQuotientOfLE h` on a quotient class
`[x]`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientOfLE_app_app_mk {D₁ D₂ : ObjectProperty C}
    (h : D₁ ≤ D₂) (F : Cᵒᵖ ⥤ Profinite.{w}) (X : Cᵒᵖ) (x : F.obj X) :
    (((subcategoryProfinitePresheafQuotientOfLE h).app F).app X)
      (Quotient.mk (subcategoryProfiniteDetectSetoid D₂ F (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid D₁ F (unop X)) x := rfl

/-- Composing the `D₂`-quotient projection with `subcategoryProfinitePresheafQuotientOfLE h`
recovers the `D₁`-quotient projection. -/
@[reassoc (attr := simp)]
lemma toSubcategoryProfinitePresheafQuotient_comp_ofLE {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    toSubcategoryProfinitePresheafQuotient D₂ ≫ subcategoryProfinitePresheafQuotientOfLE h =
      toSubcategoryProfinitePresheafQuotient D₁ := rfl

/-- Uniqueness of the profinite comparison natural transformation for `D₁ ≤ D₂`. -/
theorem subcategoryProfinitePresheafQuotientOfLE_unique {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂)
    {θ : subcategoryProfinitePresheafQuotient D₂ ⟶ subcategoryProfinitePresheafQuotient D₁}
    (hθ : toSubcategoryProfinitePresheafQuotient D₂ ≫ θ =
      toSubcategoryProfinitePresheafQuotient D₁) :
    θ = subcategoryProfinitePresheafQuotientOfLE h :=
  (cancel_epi (toSubcategoryProfinitePresheafQuotient D₂)).mp
    (hθ.trans (toSubcategoryProfinitePresheafQuotient_comp_ofLE h).symm)

/-- Identity comparison law for `subcategoryProfinitePresheafQuotientOfLE`. -/
@[simp]
theorem subcategoryProfinitePresheafQuotientOfLE_refl (D : ObjectProperty C) :
    subcategoryProfinitePresheafQuotientOfLE (le_refl D) =
      𝟙 (subcategoryProfinitePresheafQuotient D) :=
  (subcategoryProfinitePresheafQuotientOfLE_unique (le_refl D) (Category.comp_id _)).symm

/-- Transitivity comparison law for `subcategoryProfinitePresheafQuotientOfLE`. -/
@[reassoc (attr := simp)]
theorem subcategoryProfinitePresheafQuotientOfLE_trans {D₁ D₂ D₃ : ObjectProperty C}
    (h₁₂ : D₁ ≤ D₂) (h₂₃ : D₂ ≤ D₃) :
    subcategoryProfinitePresheafQuotientOfLE h₂₃ ≫ subcategoryProfinitePresheafQuotientOfLE h₁₂ =
      subcategoryProfinitePresheafQuotientOfLE (h₁₂.trans h₂₃) := by
  refine subcategoryProfinitePresheafQuotientOfLE_unique (h₁₂.trans h₂₃) ?_
  rw [← Category.assoc, toSubcategoryProfinitePresheafQuotient_comp_ofLE,
    toSubcategoryProfinitePresheafQuotient_comp_ofLE]

/-- For `D₁ ≤ D₂`, each component of `subcategoryProfinitePresheafQuotientOfLE h` is surjective. -/
theorem surjective_subcategoryProfinitePresheafQuotientOfLE_app_app {D₁ D₂ : ObjectProperty C}
    (h : D₁ ≤ D₂) (F : Cᵒᵖ ⥤ Profinite.{w}) (X : Cᵒᵖ) :
    Function.Surjective (((subcategoryProfinitePresheafQuotientOfLE h).app F).app X) :=
  fun q ↦ Quotient.inductionOn q fun x ↦
  ⟨Quotient.mk (subcategoryProfiniteDetectSetoid D₂ F (unop X)) x, rfl⟩

/-- For `D₁ ≤ D₂`, `(subcategoryProfinitePresheafQuotientOfLE h).app F` is an epimorphism. -/
instance instEpiSubcategoryProfinitePresheafQuotientOfLEApp {D₁ D₂ : ObjectProperty C}
    (h : D₁ ≤ D₂) (F : Cᵒᵖ ⥤ Profinite.{w}) :
    Epi ((subcategoryProfinitePresheafQuotientOfLE h).app F) :=
  (epi_profinitePresheaf_iff_forall_surjective _).mpr
    (surjective_subcategoryProfinitePresheafQuotientOfLE_app_app h F)

/-- For `D₁ ≤ D₂`, `subcategoryProfinitePresheafQuotientOfLE h` is an epimorphism. -/
instance instEpiSubcategoryProfinitePresheafQuotientOfLE {D₁ D₂ : ObjectProperty C}
    (h : D₁ ≤ D₂) : Epi (subcategoryProfinitePresheafQuotientOfLE h) :=
  (NatTrans.epi_iff_epi_app _).mpr fun F ↦
    instEpiSubcategoryProfinitePresheafQuotientOfLEApp h F

/-- For `D = ⊤`, `toSubcategoryProfinitePresheafQuotientApp ⊤ F` is a natural isomorphism. -/
instance instIsIsoToSubcategoryProfinitePresheafQuotientAppTop (F : Cᵒᵖ ⥤ Profinite.{w}) :
    IsIso (toSubcategoryProfinitePresheafQuotientApp (⊤ : ObjectProperty C) F) := by
  rw [← toSubcategoryProfinitePresheafQuotient_app]
  exact (isSubcategoryProfiniteSeparated_iff_isIso_toApp ⊤ F).mp fun X _ _ hxy ↦ by
    simpa using hxy trivial (𝟙 X)

/-- For `D = ⊤`, `toSubcategoryProfinitePresheafQuotient ⊤` is a natural isomorphism. -/
instance instIsIsoToSubcategoryProfinitePresheafQuotientTop :
    IsIso (toSubcategoryProfinitePresheafQuotient (⊤ : ObjectProperty C) :
      𝟭 (Cᵒᵖ ⥤ Profinite.{w}) ⟶ subcategoryProfinitePresheafQuotient ⊤) := by
  have : ∀ F : Cᵒᵖ ⥤ Profinite.{w},
      IsIso ((toSubcategoryProfinitePresheafQuotient (⊤ : ObjectProperty C)).app F) :=
    fun F ↦ instIsIsoToSubcategoryProfinitePresheafQuotientAppTop F
  exact NatIso.isIso_of_isIso_app (toSubcategoryProfinitePresheafQuotient (⊤ : ObjectProperty C))

/-- The canonical natural isomorphism $\mathrm{Id} \cong \beta_\top^{\mathrm{prof}}$ on
`Cᵒᵖ ⥤ Profinite.{w}`. -/
noncomputable def subcategoryProfinitePresheafQuotientTopIso :
    𝟭 (Cᵒᵖ ⥤ Profinite.{w}) ≅ subcategoryProfinitePresheafQuotient (⊤ : ObjectProperty C) :=
  asIso (toSubcategoryProfinitePresheafQuotient (⊤ : ObjectProperty C))

/-- Definitional unfolding of `subcategoryProfinitePresheafQuotientTopIso`. -/
lemma subcategoryProfinitePresheafQuotientTopIso_def :
    subcategoryProfinitePresheafQuotientTopIso.{w} (C := C) =
      asIso (toSubcategoryProfinitePresheafQuotient (⊤ : ObjectProperty C)) := rfl

/-- Forward morphism of `subcategoryProfinitePresheafQuotientTopIso`. -/
@[simp, grind =]
lemma subcategoryProfinitePresheafQuotientTopIso_hom :
    (subcategoryProfinitePresheafQuotientTopIso.{w} (C := C)).hom =
      toSubcategoryProfinitePresheafQuotient (⊤ : ObjectProperty C) := rfl

/-- For `D = ⊥`, each value of `(subcategoryProfinitePresheafQuotient ⊥).obj F` is a
subsingleton. -/
instance instSubsingletonSubcategoryProfinitePresheafQuotientBotObj (F : Cᵒᵖ ⥤ Profinite.{w})
    (X : Cᵒᵖ) :
    Subsingleton (((subcategoryProfinitePresheafQuotient (⊥ : ObjectProperty C)).obj F).obj X) :=
  ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    (quotient_subcategoryProfiniteDetectSetoid_eq_iff ⊥ F (unop X) x y).mpr
      fun _ hY ↦ False.elim hY⟩

/-- If `η.app X` is surjective, then `((subcategoryProfinitePresheafQuotient D).map η).app X`
is surjective. -/
lemma surjective_subcategoryProfinitePresheafQuotient_map_app (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Profinite.{w}} {η : F ⟶ G} {X : Cᵒᵖ} (hη : Function.Surjective (η.app X)) :
    Function.Surjective (((subcategoryProfinitePresheafQuotient D).map η).app X) :=
  fun q ↦ Quotient.inductionOn q fun y ↦
  Exists.elim (hη y) fun x hx ↦
    ⟨Quotient.mk (subcategoryProfiniteDetectSetoid D F (unop X)) x, hx ▸ rfl⟩

/-- `subcategoryProfinitePresheafQuotient D` preserves epimorphisms in `Cᵒᵖ ⥤ Profinite.{w}`. -/
instance instPreservesEpimorphismsSubcategoryProfinitePresheafQuotient (D : ObjectProperty C) :
    (subcategoryProfinitePresheafQuotient D :
      (Cᵒᵖ ⥤ Profinite.{w}) ⥤ (Cᵒᵖ ⥤ Profinite.{w})).PreservesEpimorphisms where
  preserves η hη := (epi_profinitePresheaf_iff_forall_surjective _).mpr fun X ↦
    surjective_subcategoryProfinitePresheafQuotient_map_app D <|
      (epi_profinitePresheaf_iff_forall_surjective η).mp hη X

/-- Monomorphism-detection theorem on `Cᵒᵖ ⥤ Profinite.{w}`:
`(subcategoryProfinitePresheafQuotient D).map ν` is a monomorphism if and only if `ν.app (op Y)`
is injective for every `Y : C` satisfying `D Y`. -/
theorem mono_subcategoryProfinitePresheafQuotient_map_iff (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (ν : F ⟶ G) :
    Mono ((subcategoryProfinitePresheafQuotient D).map ν) ↔
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  rw [mono_profinitePresheaf_iff_forall_injective]
  refine ⟨fun h Y hY x y hxy ↦ ?_, fun hν X q₁ q₂ ↦ ?_⟩
  · apply (bijective_toSubcategoryProfinitePresheafQuotient_app_app_of_prop F hY).1
    exact h (op Y) (congrArg (Quotient.mk (subcategoryProfiniteDetectSetoid D G Y)) hxy)
  · rcases X with ⟨X⟩
    refine Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦
      (quotient_subcategoryProfiniteDetectSetoid_eq_iff D F X x y).mpr fun Y hY u ↦ hν hY ?_
    have hx := ConcreteCategory.congr_hom (ν.naturality u.op) x
    have hy := ConcreteCategory.congr_hom (ν.naturality u.op) y
    simp only [ConcreteCategory.comp_apply] at hx hy
    rw [hx, hy]; exact (quotient_subcategoryProfiniteDetectSetoid_eq_iff D G X _ _).mp hxy hY u

/-- `(subcategoryProfinitePresheafQuotient D).map ν` is a monomorphism in `Cᵒᵖ ⥤ Profinite.{w}`
if and only if `Functor.whiskerLeft D.ι.op ν` is a monomorphism in
`D.FullSubcategoryᵒᵖ ⥤ Profinite.{w}`. -/
theorem mono_subcategoryProfinitePresheafQuotient_map_iff_mono_whiskerLeft (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (ν : F ⟶ G) :
    Mono ((subcategoryProfinitePresheafQuotient D).map ν) ↔
      Mono (Functor.whiskerLeft D.ι.op ν) := by
  rw [mono_subcategoryProfinitePresheafQuotient_map_iff,
    mono_profinitePresheaf_iff_forall_injective]
  exact ⟨fun h Z ↦ h (unop Z).property, fun h Y hY ↦ h (op ⟨Y, hY⟩)⟩

/-- Postcomposing `descSubcategoryProfinitePresheafQuotient ν hG` with the quotient projection
on `G` equals `(subcategoryProfinitePresheafQuotient D).map ν`. -/
@[reassoc (attr := simp)]
lemma descSubcategoryProfinitePresheafQuotient_comp_toApp {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (ν : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G) :
    descSubcategoryProfinitePresheafQuotient ν hG ≫
      toSubcategoryProfinitePresheafQuotientApp D G =
      (subcategoryProfinitePresheafQuotient D).map ν := by
  ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- When `G` is `D`-separated in `Cᵒᵖ ⥤ Profinite.{w}`, the descended morphism
`descSubcategoryProfinitePresheafQuotient ν hG` is a monomorphism if and only if `ν.app (op Y)`
is injective for every `Y : C` satisfying `D Y`. -/
theorem mono_descSubcategoryProfinitePresheafQuotient_iff {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Profinite.{w}} (ν : F ⟶ G) (hG : IsSubcategoryProfiniteSeparated D G) :
    Mono (descSubcategoryProfinitePresheafQuotient ν hG) ↔
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  have hIso : IsIso (toSubcategoryProfinitePresheafQuotientApp D G) := by
    rw [← toSubcategoryProfinitePresheafQuotient_app]
    exact (isSubcategoryProfiniteSeparated_iff_isIso_toApp D G).mp hG
  rw [← mono_subcategoryProfinitePresheafQuotient_map_iff D ν,
    ← descSubcategoryProfinitePresheafQuotient_comp_toApp ν hG]
  exact ⟨fun _ ↦ mono_comp _ _, fun h ↦ @mono_of_mono _ _ _ _ _
    (descSubcategoryProfinitePresheafQuotient ν hG)
    (toSubcategoryProfinitePresheafQuotientApp D G) h⟩

/-- `subcategoryProfinitePresheafQuotient D` preserves monomorphisms in `Cᵒᵖ ⥤ Profinite.{w}`. -/
instance instPreservesMonomorphismsSubcategoryProfinitePresheafQuotient (D : ObjectProperty C) :
    (subcategoryProfinitePresheafQuotient D :
      (Cᵒᵖ ⥤ Profinite.{w}) ⥤ (Cᵒᵖ ⥤ Profinite.{w})).PreservesMonomorphisms where
  preserves ν hν := (mono_subcategoryProfinitePresheafQuotient_map_iff D ν).mpr fun Y _ ↦
    (mono_profinitePresheaf_iff_forall_injective ν).mp hν (op Y)

/-- `subcategoryProfinitePresheafQuotient D` preserves products of shape `Discrete J` whenever
`Profinite.{w}` and `Type w` have them and `forget Profinite.{w}` preserves them. -/
instance instPreservesDiscreteProductsSubcategoryProfiniteQuotient
    (D : ObjectProperty C) (J : Type w') [HasLimitsOfShape (Discrete J) Profinite.{w}]
    [HasLimitsOfShape (Discrete J) (Type w)]
    [PreservesLimitsOfShape (Discrete J) (forget Profinite.{w})] :
    PreservesLimitsOfShape (Discrete J) (subcategoryProfinitePresheafQuotient D :
      (Cᵒᵖ ⥤ Profinite.{w}) ⥤ (Cᵒᵖ ⥤ Profinite.{w})) := by
  have : ReflectsLimitsOfShape (Discrete J) (forget Profinite.{w}) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have : PreservesLimitsOfShape (Discrete J)
      ((Functor.whiskeringRight Cᵒᵖ Profinite.{w} (Type w)).obj (forget Profinite.{w})) :=
    preservesLimitsOfShape_of_evaluation _ (Discrete J) fun X ↦
      preservesLimitsOfShape_of_natIso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp) :
          (evaluation Cᵒᵖ Profinite.{w}).obj X ⋙ forget Profinite.{w} ≅
            (Functor.whiskeringRight Cᵒᵖ Profinite.{w} (Type w)).obj (forget Profinite.{w}) ⋙
              (evaluation Cᵒᵖ (Type w)).obj X)
  refine preservesLimitsOfShape_of_evaluation _ (Discrete J) fun X ↦ ?_
  have e : (subcategoryProfinitePresheafQuotient D ⋙ (evaluation Cᵒᵖ Profinite.{w}).obj X) ⋙
      forget Profinite.{w} ≅
      ((Functor.whiskeringRight Cᵒᵖ Profinite.{w} (Type w)).obj (forget Profinite.{w}) ⋙
        subcategoryPresheafQuotient D) ⋙ (evaluation Cᵒᵖ (Type w)).obj X :=
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)).trans
      (Functor.isoWhiskerRight (subcategoryProfinitePresheafQuotientForgetIso D)
        ((evaluation Cᵒᵖ (Type w)).obj X))
  have : PreservesLimitsOfShape (Discrete J)
      ((subcategoryProfinitePresheafQuotient D ⋙ (evaluation Cᵒᵖ Profinite.{w}).obj X) ⋙
        forget Profinite.{w}) := preservesLimitsOfShape_of_natIso e.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget Profinite.{w})

/-- `subcategoryProfinitePresheafQuotient D` unconditionally preserves all small discrete products
indexed by `J : Type w` in `Cᵒᵖ ⥤ Profinite.{w}`. -/
theorem preservesLimitsOfShape_discrete_subcategoryProfiniteQuotient
    (D : ObjectProperty C) (J : Type w) :
    PreservesLimitsOfShape (Discrete J) (subcategoryProfinitePresheafQuotient D :
      (Cᵒᵖ ⥤ Profinite.{w}) ⥤ (Cᵒᵖ ⥤ Profinite.{w})) := inferInstance

/-- `subcategoryProfinitePresheafQuotient D` preserves finite products in `Cᵒᵖ ⥤ Profinite.{w}`. -/
instance instPreservesFiniteProductsSubcategoryProfinitePresheafQuotient (D : ObjectProperty C) :
    PreservesFiniteProducts (subcategoryProfinitePresheafQuotient D :
      (Cᵒᵖ ⥤ Profinite.{w}) ⥤ (Cᵒᵖ ⥤ Profinite.{w})) where
  preserves _ := inferInstance

end CategoryTheory

end ProfiniteSubcategoryPresheafQuotient

section WalkingArrowProfiniteWitness

open CategoryTheory Opposite

namespace CategoryTheory

/-- Concrete profinite-valued presheaf on `(Fin 2)ᵒᵖ` witnessing strict subcategory collapse. -/
@[implicit_reducible]
def finTwoCollapseProfinitePresheaf : (Fin 2)ᵒᵖ ⥤ Profinite :=
  finTwoCollapseFintypePresheaf ⋙ FintypeCat.toProfinite

/-- Definitional unfolding of `finTwoCollapseProfinitePresheaf`. -/
lemma finTwoCollapseProfinitePresheaf_def :
    finTwoCollapseProfinitePresheaf = finTwoCollapseFintypePresheaf ⋙ FintypeCat.toProfinite := rfl

/-- Object evaluation of `finTwoCollapseProfinitePresheaf` at any object of `(Fin 2)ᵒᵖ`. -/
@[simp, grind =]
lemma finTwoCollapseProfinitePresheaf_obj (X : (Fin 2)ᵒᵖ) :
    finTwoCollapseProfinitePresheaf.obj X = FintypeCat.toProfinite.obj (FintypeCat.of (Fin 3)) :=
  rfl

/-- Negative profinite witness: `finTwoCollapseProfinitePresheaf` is not
`finTwoZeroObjProp`-separated. -/
theorem not_isSubcategoryProfiniteSeparated_finTwoCollapseProfinite :
    ¬ IsSubcategoryProfiniteSeparated finTwoZeroObjProp finTwoCollapseProfinitePresheaf := by
  rw [isSubcategoryProfiniteSeparated_iff]
  intro hsep
  let z0 : finTwoCollapseProfinitePresheaf.obj (op (1 : Fin 2)) := (0 : Fin 3)
  let z1 : finTwoCollapseProfinitePresheaf.obj (op (1 : Fin 2)) := (1 : Fin 3)
  have heq : z0 = z1 := hsep 1 z0 z1 fun Y hY u ↦ by
    obtain rfl : Y = 0 := (finTwoZeroObjProp_iff Y).mp hY
    change (FintypeCat.toProfinite.map (finTwoCollapseFintypePresheaf.map u.op)) z0 =
      (FintypeCat.toProfinite.map (finTwoCollapseFintypePresheaf.map u.op)) z1
    rw [finTwoCollapseFintypePresheaf_map]
    rfl
  have hval : (z0 : Fin 3).val = (z1 : Fin 3).val := congrArg Fin.val heq
  exact absurd hval (by decide)

/-- Genuine `[Nontrivial]` profinite witness: the profinite quotient at `op 1` of
`finTwoCollapseProfinitePresheaf` is `[Nontrivial]`. -/
scoped instance instNontrivialProfiniteQuotientFinTwoCollapse : Nontrivial
      (((subcategoryProfinitePresheafQuotient finTwoZeroObjProp).obj
      finTwoCollapseProfinitePresheaf).obj (op (1 : Fin 2))) := by
  let z0 : finTwoCollapseProfinitePresheaf.obj (op (1 : Fin 2)) := (0 : Fin 3)
  let z2 : finTwoCollapseProfinitePresheaf.obj (op (1 : Fin 2)) := (2 : Fin 3)
  refine ⟨⟨Quotient.mk _ z0, Quotient.mk _ z2, fun h ↦ ?_⟩⟩
  have hrel := (quotient_subcategoryProfiniteDetectSetoid_eq_iff finTwoZeroObjProp
    finTwoCollapseProfinitePresheaf 1 z0 z2).mp h
  have h01 := hrel finTwoZeroObjProp_zero (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  change (FintypeCat.toProfinite.map (finTwoCollapseFintypePresheaf.map _)) z0 =
    (FintypeCat.toProfinite.map (finTwoCollapseFintypePresheaf.map _)) z2 at h01
  rw [finTwoCollapseFintypePresheaf_map] at h01
  have hval : (finThreeCollapse 0).val = (finThreeCollapse 2).val := congrArg Fin.val h01
  exact absurd hval (by decide)

/-- Positive profinite witness on a `[Nontrivial]` carrier: the profinite quotient of
`finTwoCollapseProfinitePresheaf` is `finTwoZeroObjProp`-separated. -/
theorem isSubcategoryProfiniteSeparated_quotient_finTwoCollapse :
    IsSubcategoryProfiniteSeparated finTwoZeroObjProp
      ((subcategoryProfinitePresheafQuotient finTwoZeroObjProp).obj
      finTwoCollapseProfinitePresheaf) :=
  isSubcategoryProfiniteSeparated_quotient_obj
    finTwoZeroObjProp finTwoCollapseProfinitePresheaf

end CategoryTheory

end WalkingArrowProfiniteWitness
