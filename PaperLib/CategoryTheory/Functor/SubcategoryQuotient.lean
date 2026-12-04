module

public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Tactic.TFAE

/-!
# Subcategory-Detected Quotient Presheaves on Set-Valued Presheaves

Given a category $\mathcal{C}$ and an object property $\mathcal{D}$ on $\mathcal{C}$, this module
develops $\mathcal{D}$-detected quotient presheaves $\beta_{\mathcal{D}} F$ on `Cᵒᵖ ⥤ Type w`. Two
sections $x, y \in F(X)$ are identified in $(\beta_{\mathcal{D}} F)(X)$ whenever they agree along
all morphisms $u : Y \to X$ with $\mathcal{D}(Y)$. We establish functoriality of
$\beta_{\mathcal{D}}$, epimorphicity of the canonical projection $\pi_{\mathcal{D}} : \mathrm{Id}
\Rightarrow \beta_{\mathcal{D}}$, natural isomorphism on the full subcategory determined by
$\mathcal{D}$, $\mathcal{D}$-separated presheaves, idempotence and universal descent, antitone
comparisons in $\mathcal{D}$ and behavior at $\top$ and $\bot$, preservation of epimorphisms,
monomorphisms, discrete products, and finite products, four-way `List.TFAE` monomorphism detection,
and a concrete `[Nontrivial]` walking-arrow witness on `Fin 2` with section carrier `Fin 3`.

## Main declarations

- `CategoryTheory.subcategoryDetectSetoid`, `CategoryTheory.subcategoryPresheafQuotientObj`,
  `CategoryTheory.subcategoryPresheafQuotient`, `CategoryTheory.toSubcategoryPresheafQuotient`:
  $\mathcal{D}$-detected equivalence relation, quotient presheaf, quotient endofunctor, and
  canonical projection natural transformation.
- `CategoryTheory.subcategoryPresheafQuotientRestrictIso`,
  `CategoryTheory.IsSubcategorySeparated`, `CategoryTheory.descSubcategoryPresheafQuotient`,
  `CategoryTheory.subcategoryPresheafQuotientHomEquiv`:
  restriction agreement, $\mathcal{D}$-separation, universal descent, and hom-set bijection.
- `CategoryTheory.subcategoryPresheafQuotientOfLE`,
  `CategoryTheory.subcategoryPresheafQuotientTopIso`,
  `CategoryTheory.instSubsingletonSubcategoryPresheafQuotientBotObj`,
  `CategoryTheory.uniqueSubcategoryPresheafQuotientBotObj`:
  antitone order comparisons and extremal object classes $\top$ and $\bot$.
- `CategoryTheory.instPreservesEpimorphismsSubcategoryPresheafQuotient`,
  `CategoryTheory.instPreservesMonomorphismsSubcategoryPresheafQuotient`,
  `CategoryTheory.instPreservesLimitsOfShapeDiscreteSubcategoryPresheafQuotient`,
  `CategoryTheory.instPreservesFiniteProductsSubcategoryPresheafQuotient`,
  `CategoryTheory.subcategoryPresheafQuotient_map_mono_tfae`:
  preservation of epimorphisms, monomorphisms, discrete products, and finite products, and four-way
  monomorphism detection.
- `CategoryTheory.finTwoZeroObjProp`, `CategoryTheory.finTwoCollapsePresheaf`,
  `CategoryTheory.not_isSubcategorySeparated_finTwoCollapsePresheaf`,
  `CategoryTheory.instNontrivialSubcategoryPresheafQuotientFinTwoCollapseObj`,
  `CategoryTheory.isSubcategorySeparated_subcategoryPresheafQuotient_finTwoCollapse`:
  set-valued `[Nontrivial]` walking-arrow witnesses.
-/

@[expose] public section

section SubcategoryPresheafQuotientConstruction

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- For an object property `D` on a category `C`, a presheaf `F : Cᵒᵖ ⥤ Type w`, and an object
`X : C`, the equivalence relation on `F.obj (op X)` identifying `x` and `y` whenever
`F.map u.op x = F.map u.op y` for every object `Y` satisfying `D Y` and morphism `u : Y ⟶ X`. -/
@[instance_reducible]
def subcategoryDetectSetoid (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) (X : C) :
    Setoid (F.obj (op X)) where
  r x y := ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y
  iseqv := ⟨fun _ _ _ _ ↦ rfl, fun h _ hY u ↦ (h hY u).symm,
    fun h₁ h₂ _ hY u ↦ (h₁ hY u).trans (h₂ hY u)⟩

/-- Definitional unfolding of `subcategoryDetectSetoid`. -/
lemma subcategoryDetectSetoid_def (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) (X : C) :
    subcategoryDetectSetoid D F X =
      { r := fun x y ↦ ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y
        iseqv := (subcategoryDetectSetoid D F X).iseqv } := rfl

/-- Equivalence unfolding the relation of `subcategoryDetectSetoid D F X`. -/
lemma subcategoryDetectSetoid_rel_iff (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) (X : C)
    (x y : F.obj (op X)) : (subcategoryDetectSetoid D F X).r x y ↔
      ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y := Iff.rfl

/-- Equality of quotient classes modulo `subcategoryDetectSetoid D F X` is agreement along all
morphisms from objects satisfying `D`. -/
lemma quotient_subcategoryDetectSetoid_eq_iff (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) (X : C)
    (x y : F.obj (op X)) : Quotient.mk (subcategoryDetectSetoid D F X) x =
      Quotient.mk (subcategoryDetectSetoid D F X) y ↔
      ∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y :=
  Quotient.eq (r := subcategoryDetectSetoid D F X)

/-- Presheaf restriction along `f : X' ⟶ X` respects the `D`-detected equivalence relation. -/
lemma subcategoryDetectSetoid_map {D : ObjectProperty C} {F : Cᵒᵖ ⥤ Type w} {X X' : C}
    (f : X' ⟶ X) {x y : F.obj (op X)} (h : (subcategoryDetectSetoid D F X).r x y) :
    (subcategoryDetectSetoid D F X').r (F.map f.op x) (F.map f.op y) :=
  fun _ hY u ↦ by simpa [op_comp, Functor.map_comp_apply] using h hY (u ≫ f)

/-- Every natural transformation `η : F ⟶ G` respects the `D`-detected equivalence relation at
each object `X : C`. -/
lemma subcategoryDetectSetoid_natTrans {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G)
    {X : C} {x y : F.obj (op X)} (h : (subcategoryDetectSetoid D F X).r x y) :
    (subcategoryDetectSetoid D G X).r (η.app (op X) x) (η.app (op X) y) := by
  intro Y hY u
  have hx := ConcreteCategory.congr_hom (η.naturality u.op) x
  have hy := ConcreteCategory.congr_hom (η.naturality u.op) y
  simp only [ConcreteCategory.comp_apply] at hx hy
  rw [← hx, ← hy, h hY u]

/-- The quotient presheaf $\beta_D F : \mathcal{C}^{\mathrm{op}} \to \mathbf{Set}$ obtained by
quotienting each section set `F.obj (op X)` by `CategoryTheory.subcategoryDetectSetoid`. -/
@[implicit_reducible]
def subcategoryPresheafQuotientObj (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w where
  obj X := Quotient (subcategoryDetectSetoid D F (unop X))
  map {_ X'} f := TypeCat.ofHom <| Quotient.lift
    (fun x ↦ Quotient.mk (subcategoryDetectSetoid D F (unop X')) (F.map f x))
    (fun _ _ h ↦ Quotient.sound (subcategoryDetectSetoid_map f.unop h))
  map_id _ := by ext q; exact Quotient.inductionOn q fun _ ↦ by simp
  map_comp _ _ := by ext q; exact Quotient.inductionOn q fun _ ↦ by simp

/-- Definitional unfolding of `subcategoryPresheafQuotientObj`. -/
lemma subcategoryPresheafQuotientObj_def (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    subcategoryPresheafQuotientObj D F =
      { obj := fun X ↦ Quotient (subcategoryDetectSetoid D F (unop X))
        map := fun {_ X'} f ↦ TypeCat.ofHom <| Quotient.lift
          (fun x ↦ Quotient.mk (subcategoryDetectSetoid D F (unop X')) (F.map f x))
          (fun _ _ h ↦ Quotient.sound (subcategoryDetectSetoid_map f.unop h))
        map_id := (subcategoryPresheafQuotientObj D F).map_id
        map_comp := (subcategoryPresheafQuotientObj D F).map_comp } := rfl

/-- The canonical projection morphism $\pi_{D, F} : F \to \beta_D F$ sending each section to its
$D$-detected equivalence class. -/
@[implicit_reducible]
def toSubcategoryPresheafQuotientApp (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    F ⟶ subcategoryPresheafQuotientObj D F where
  app X := TypeCat.ofHom (Quotient.mk (subcategoryDetectSetoid D F (unop X)))
  naturality _ _ _ := rfl

/-- Definitional unfolding of `toSubcategoryPresheafQuotientApp`. -/
lemma toSubcategoryPresheafQuotientApp_def (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    toSubcategoryPresheafQuotientApp D F =
      { app := fun X ↦ TypeCat.ofHom (Quotient.mk (subcategoryDetectSetoid D F (unop X)))
        naturality := fun _ _ _ ↦ rfl } := rfl

/-- The $D$-detected quotient endofunctor
$\beta_D : (\mathcal{C}^{\mathrm{op}} \to \mathbf{Set}) \to
(\mathcal{C}^{\mathrm{op}} \to \mathbf{Set})$. -/
@[implicit_reducible]
def subcategoryPresheafQuotient (D : ObjectProperty C) : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w) where
  obj F := subcategoryPresheafQuotientObj D F
  map {_ G} η :=
    { app := fun X ↦ TypeCat.ofHom <| Quotient.lift
        (fun x ↦ Quotient.mk (subcategoryDetectSetoid D G (unop X)) (η.app X x))
        (fun _ _ h ↦ Quotient.sound (subcategoryDetectSetoid_natTrans η h))
      naturality := fun {_ X'} f ↦ by
        ext q
        refine Quotient.inductionOn q fun x ↦ ?_
        have hnat := ConcreteCategory.congr_hom (η.naturality f) x
        simp only [ConcreteCategory.comp_apply] at hnat
        exact congrArg (Quotient.mk (subcategoryDetectSetoid D G (unop X'))) hnat }
  map_id _ := by ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl
  map_comp _ _ := by ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional unfolding of `subcategoryPresheafQuotient`. -/
lemma subcategoryPresheafQuotient_def (D : ObjectProperty C) :
    (subcategoryPresheafQuotient D : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)) =
      { obj := subcategoryPresheafQuotientObj D
        map := (subcategoryPresheafQuotient D).map
        map_id := (subcategoryPresheafQuotient D).map_id
        map_comp := (subcategoryPresheafQuotient D).map_comp } := rfl

/-- Object evaluation of `subcategoryPresheafQuotient D` at `F`. -/
lemma subcategoryPresheafQuotient_obj (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    (subcategoryPresheafQuotient D).obj F = subcategoryPresheafQuotientObj D F := rfl

/-- The canonical projection natural transformation $\pi_D : \mathrm{Id} \Rightarrow \beta_D$ on
set-valued presheaves. -/
@[implicit_reducible]
def toSubcategoryPresheafQuotient (D : ObjectProperty C) :
    𝟭 (Cᵒᵖ ⥤ Type w) ⟶ subcategoryPresheafQuotient D where
  app F := toSubcategoryPresheafQuotientApp D F
  naturality _ _ _ := rfl

/-- Definitional unfolding of `toSubcategoryPresheafQuotient`. -/
lemma toSubcategoryPresheafQuotient_def (D : ObjectProperty C) :
    (toSubcategoryPresheafQuotient D : 𝟭 (Cᵒᵖ ⥤ Type w) ⟶ subcategoryPresheafQuotient D) =
      { app := toSubcategoryPresheafQuotientApp D, naturality := fun _ _ _ ↦ rfl } := rfl

/-- Component at `F` of `toSubcategoryPresheafQuotient D`. -/
@[simp, grind =]
lemma toSubcategoryPresheafQuotient_app (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    (toSubcategoryPresheafQuotient D).app F = toSubcategoryPresheafQuotientApp D F := rfl

/-- Pointwise evaluation of `(toSubcategoryPresheafQuotientApp D F).app X`. -/
@[simp, grind =]
lemma toSubcategoryPresheafQuotientApp_app_apply (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w)
    (X : Cᵒᵖ) (x : F.obj X) : ((toSubcategoryPresheafQuotientApp D F).app X) x =
      Quotient.mk (subcategoryDetectSetoid D F (unop X)) x := rfl

/-- Evaluating $\pi_{D, F}$ at `X` sends a section `x` to its equivalence class in
`Quotient (subcategoryDetectSetoid D F (unop X))`. -/
lemma toSubcategoryPresheafQuotient_app_app_apply (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w)
    (X : Cᵒᵖ) (x : F.obj X) : (((toSubcategoryPresheafQuotient D).app F).app X) x =
      Quotient.mk (subcategoryDetectSetoid D F (unop X)) x := rfl

/-- Action of `((subcategoryPresheafQuotient D).obj F).map f` on a quotient class. -/
@[simp, grind =]
lemma subcategoryPresheafQuotient_obj_map_mk (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w)
    {X X' : Cᵒᵖ} (f : X ⟶ X') (x : F.obj X) : ((subcategoryPresheafQuotient D).obj F).map f
      (Quotient.mk (subcategoryDetectSetoid D F (unop X)) x) =
      Quotient.mk (subcategoryDetectSetoid D F (unop X')) (F.map f x) := rfl

/-- Action of `((subcategoryPresheafQuotient D).map η).app X` on a quotient class. -/
@[simp, grind =]
lemma subcategoryPresheafQuotient_map_app_mk (D : ObjectProperty C) {F G : Cᵒᵖ ⥤ Type w}
    (η : F ⟶ G) (X : Cᵒᵖ) (x : F.obj X) : (((subcategoryPresheafQuotient D).map η).app X)
      (Quotient.mk (subcategoryDetectSetoid D F (unop X)) x) =
      Quotient.mk (subcategoryDetectSetoid D G (unop X)) (η.app X x) := rfl

end CategoryTheory

end SubcategoryPresheafQuotientConstruction

section SubcategorySeparationAndUniversalProperty

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- At every object `X : Cᵒᵖ`, the canonical projection
`(((toSubcategoryPresheafQuotient D).app F).app X)` is surjective. -/
theorem surjective_toSubcategoryPresheafQuotient_app_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ) :
    Function.Surjective (((toSubcategoryPresheafQuotient D).app F).app X) :=
  Quotient.mk_surjective

/-- The canonical projection `toSubcategoryPresheafQuotientApp D F` is an epimorphism in
`Cᵒᵖ ⥤ Type w`. -/
instance instEpiToSubcategoryPresheafQuotientApp (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    Epi (toSubcategoryPresheafQuotientApp D F) :=
  (NatTrans.epi_iff_epi_app _).mpr fun X ↦
    (epi_iff_surjective _).mpr (surjective_toSubcategoryPresheafQuotient_app_app D F X)

/-- The canonical projection `(toSubcategoryPresheafQuotient D).app F` is an epimorphism in
`Cᵒᵖ ⥤ Type w`. -/
theorem epi_toSubcategoryPresheafQuotient_app (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    Epi ((toSubcategoryPresheafQuotient D).app F) := instEpiToSubcategoryPresheafQuotientApp D F

/-- The natural transformation `toSubcategoryPresheafQuotient D` is an epimorphism in the
endofunctor category `(Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)`. -/
instance instEpiToSubcategoryPresheafQuotient (D : ObjectProperty C) :
    Epi (toSubcategoryPresheafQuotient D) :=
  (NatTrans.epi_iff_epi_app _).mpr fun F ↦ epi_toSubcategoryPresheafQuotient_app D F

/-- On any object `Y : C` satisfying `D Y`, the canonical projection is injective at `op Y`. -/
lemma injective_toSubcategoryPresheafQuotient_app_app_of_prop {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Type w) {Y : C} (hY : D Y) :
    Function.Injective (((toSubcategoryPresheafQuotient D).app F).app (op Y)) := fun x y hxy ↦ by
  simpa using (quotient_subcategoryDetectSetoid_eq_iff D F Y x y).mp hxy hY (𝟙 Y)

/-- On any object `Y : C` satisfying `D Y`, the canonical projection
`(((toSubcategoryPresheafQuotient D).app F).app (op Y))` is bijective. -/
theorem bijective_toSubcategoryPresheafQuotient_app_app_of_prop {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Type w) {Y : C} (hY : D Y) :
    Function.Bijective (((toSubcategoryPresheafQuotient D).app F).app (op Y)) :=
  ⟨injective_toSubcategoryPresheafQuotient_app_app_of_prop F hY,
    surjective_toSubcategoryPresheafQuotient_app_app D F (op Y)⟩

/-- On any object `Y : C` satisfying `D Y`, the canonical projection is an isomorphism at `op Y`. -/
lemma isIso_toSubcategoryPresheafQuotient_app_app_of_prop {D : ObjectProperty C}
    (F : Cᵒᵖ ⥤ Type w) {Y : C} (hY : D Y) :
    IsIso (((toSubcategoryPresheafQuotient D).app F).app (op Y)) :=
  (isIso_iff_bijective _).mpr
    (bijective_toSubcategoryPresheafQuotient_app_app_of_prop F hY)

/-- Restricting `toSubcategoryPresheafQuotientApp D F` along
`D.ι.op : D.FullSubcategoryᵒᵖ ⥤ Cᵒᵖ` yields a natural isomorphism. -/
instance instIsIsoWhiskerLeftToSubcategoryPresheafQuotientApp (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Type w) :
    IsIso (Functor.whiskerLeft D.ι.op (toSubcategoryPresheafQuotientApp D F)) := by
  have : ∀ Y : D.FullSubcategoryᵒᵖ,
      IsIso ((Functor.whiskerLeft D.ι.op (toSubcategoryPresheafQuotientApp D F)).app Y) :=
    fun Y ↦ isIso_toSubcategoryPresheafQuotient_app_app_of_prop F (unop Y).property
  exact NatIso.isIso_of_isIso_app
    (Functor.whiskerLeft D.ι.op (toSubcategoryPresheafQuotientApp D F))

/-- Restricting `(toSubcategoryPresheafQuotient D).app F` along
`D.ι.op : D.FullSubcategoryᵒᵖ ⥤ Cᵒᵖ` yields a natural isomorphism. -/
theorem isIso_whiskerLeft_toSubcategoryPresheafQuotient_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Type w) :
    IsIso (Functor.whiskerLeft D.ι.op ((toSubcategoryPresheafQuotient D).app F)) :=
  instIsIsoWhiskerLeftToSubcategoryPresheafQuotientApp D F

/-- The canonical natural isomorphism
`D.ι.op ⋙ F ≅ D.ι.op ⋙ (subcategoryPresheafQuotient D).obj F` exhibiting that $\beta_D F$ agrees
with $F$ on the full subcategory determined by $D$. -/
noncomputable def subcategoryPresheafQuotientRestrictIso (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Type w) : D.ι.op ⋙ F ≅ D.ι.op ⋙ (subcategoryPresheafQuotient D).obj F :=
  asIso (Functor.whiskerLeft D.ι.op (toSubcategoryPresheafQuotientApp D F))

/-- Definitional unfolding of `subcategoryPresheafQuotientRestrictIso`. -/
lemma subcategoryPresheafQuotientRestrictIso_def (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    subcategoryPresheafQuotientRestrictIso D F =
      asIso (Functor.whiskerLeft D.ι.op (toSubcategoryPresheafQuotientApp D F)) := rfl

/-- The forward morphism of `subcategoryPresheafQuotientRestrictIso D F` is the whiskered
projection. -/
@[simp, grind =]
lemma subcategoryPresheafQuotientRestrictIso_hom (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    (subcategoryPresheafQuotientRestrictIso D F).hom =
      Functor.whiskerLeft D.ι.op (toSubcategoryPresheafQuotientApp D F) := rfl

/-- A set-valued presheaf `F : Cᵒᵖ ⥤ Type w` is `D`-separated if sections over any `X : C` are
uniquely determined by their restrictions along morphisms `u : Y ⟶ X` with `D Y`. -/
def IsSubcategorySeparated (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ (X : C) (x y : F.obj (op X)),
    (∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y) → x = y

/-- Definitional unfolding of `IsSubcategorySeparated`. -/
lemma isSubcategorySeparated_def (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    IsSubcategorySeparated D F = ∀ (X : C) (x y : F.obj (op X)),
      (∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y) → x = y := rfl

/-- Definitional characterization of `CategoryTheory.IsSubcategorySeparated`: sections over every
object `X : C` are equal whenever they agree along all morphisms `u : Y ⟶ X` with `D Y`. -/
@[grind =]
lemma isSubcategorySeparated_iff (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    IsSubcategorySeparated D F ↔ ∀ (X : C) (x y : F.obj (op X)),
      (∀ ⦃Y : C⦄, D Y → ∀ (u : Y ⟶ X), F.map u.op x = F.map u.op y) → x = y := Iff.rfl

/-- `IsSubcategorySeparated D` is preserved under natural isomorphism. -/
lemma IsSubcategorySeparated.of_iso {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w}
    (hF : IsSubcategorySeparated D F) (e : F ≅ G) : IsSubcategorySeparated D G := by
  intro X x y hxy
  apply ((isIso_iff_bijective (e.inv.app (op X))).mp inferInstance).1
  refine hF X _ _ fun Y hY u ↦ ?_
  have hx := ConcreteCategory.congr_hom (e.inv.naturality u.op) x
  have hy := ConcreteCategory.congr_hom (e.inv.naturality u.op) y
  simp only [ConcreteCategory.comp_apply] at hx hy
  rw [← hx, ← hy, hxy hY u]

/-- `IsSubcategorySeparated D` is invariant under natural isomorphism. -/
lemma isSubcategorySeparated_iff_of_iso {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w}
    (e : F ≅ G) : IsSubcategorySeparated D F ↔ IsSubcategorySeparated D G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `IsSubcategorySeparated` is monotone in the detecting object property `D`. -/
lemma IsSubcategorySeparated.mono {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) {F : Cᵒᵖ ⥤ Type w}
    (hF : IsSubcategorySeparated D₁ F) : IsSubcategorySeparated D₂ F :=
  fun X x y hxy ↦ hF X x y fun _ hY u ↦ hxy (h _ hY) u

/-- A presheaf `F` is `D`-separated if and only if the canonical projection
`(toSubcategoryPresheafQuotient D).app F` is a natural isomorphism. -/
theorem isSubcategorySeparated_iff_isIso_toSubcategoryPresheafQuotient_app (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Type w) :
    IsSubcategorySeparated D F ↔ IsIso ((toSubcategoryPresheafQuotient D).app F) := by
  constructor
  · intro hF
    rw [toSubcategoryPresheafQuotient_app]
    have : ∀ X : Cᵒᵖ, IsIso ((toSubcategoryPresheafQuotientApp D F).app X) := fun X ↦
      (isIso_iff_bijective _).mpr ⟨fun x y hxy ↦ hF (unop X) x y
          ((quotient_subcategoryDetectSetoid_eq_iff D F (unop X) x y).mp hxy),
          Quotient.mk_surjective⟩
    exact NatIso.isIso_of_isIso_app (toSubcategoryPresheafQuotientApp D F)
  · intro _ X x y hxy
    have hinj := (isIso_iff_bijective (((toSubcategoryPresheafQuotient D).app F).app (op X))).mp
      inferInstance |>.1
    exact hinj ((quotient_subcategoryDetectSetoid_eq_iff D F X x y).mpr hxy)

/-- For every presheaf `F`, the quotient presheaf `(subcategoryPresheafQuotient D).obj F` is
`D`-separated. -/
theorem isSubcategorySeparated_subcategoryPresheafQuotient_obj (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Type w) : IsSubcategorySeparated D ((subcategoryPresheafQuotient D).obj F) :=
  fun X q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y hq ↦
  (quotient_subcategoryDetectSetoid_eq_iff D F X x y).mpr fun _ hY u ↦
    injective_toSubcategoryPresheafQuotient_app_app_of_prop F hY (hq hY u)

/-- Idempotence of $\beta_D$: the canonical projection on
`(subcategoryPresheafQuotient D).obj F` is a natural isomorphism. -/
instance instIsIsoToSubcategoryPresheafQuotientAppObj (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    IsIso (toSubcategoryPresheafQuotientApp D ((subcategoryPresheafQuotient D).obj F)) := by
  rw [← toSubcategoryPresheafQuotient_app]
  exact (isSubcategorySeparated_iff_isIso_toSubcategoryPresheafQuotient_app D _).mp
    (isSubcategorySeparated_subcategoryPresheafQuotient_obj D F)

/-- The canonical idempotence isomorphism $\beta_D F \cong \beta_D(\beta_D F)$. -/
noncomputable def subcategoryPresheafQuotientIdempotentIso (D : ObjectProperty C)
    (F : Cᵒᵖ ⥤ Type w) : (subcategoryPresheafQuotient D).obj F ≅
      (subcategoryPresheafQuotient D).obj ((subcategoryPresheafQuotient D).obj F) :=
  asIso (toSubcategoryPresheafQuotientApp D ((subcategoryPresheafQuotient D).obj F))

/-- Definitional unfolding of `subcategoryPresheafQuotientIdempotentIso`. -/
lemma subcategoryPresheafQuotientIdempotentIso_def (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    subcategoryPresheafQuotientIdempotentIso D F =
      asIso (toSubcategoryPresheafQuotientApp D ((subcategoryPresheafQuotient D).obj F)) := rfl

/-- The forward morphism of `subcategoryPresheafQuotientIdempotentIso D F` is the canonical
projection. -/
@[simp, grind =]
lemma subcategoryPresheafQuotientIdempotentIso_hom (D : ObjectProperty C) (F : Cᵒᵖ ⥤ Type w) :
    (subcategoryPresheafQuotientIdempotentIso D F).hom =
      toSubcategoryPresheafQuotientApp D ((subcategoryPresheafQuotient D).obj F) := rfl

/-- Universal descent of a presheaf morphism `η : F ⟶ G` into a `D`-separated presheaf `G`
across the quotient `(subcategoryPresheafQuotient D).obj F`. -/
def descSubcategoryPresheafQuotient {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G)
    (hG : IsSubcategorySeparated D G) : (subcategoryPresheafQuotient D).obj F ⟶ G where
  app X := TypeCat.ofHom <| Quotient.lift (η.app X) fun x y hxy ↦
    hG (unop X) (η.app X x) (η.app X y) (subcategoryDetectSetoid_natTrans η hxy)
  naturality _ _ f := by
    ext q; exact Quotient.inductionOn q fun x ↦ ConcreteCategory.congr_hom (η.naturality f) x

/-- Definitional unfolding of `descSubcategoryPresheafQuotient`. -/
lemma descSubcategoryPresheafQuotient_def {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G)
    (hG : IsSubcategorySeparated D G) :
    descSubcategoryPresheafQuotient η hG =
      { app := fun X ↦ TypeCat.ofHom <| Quotient.lift (η.app X) fun x y hxy ↦
          hG (unop X) (η.app X x) (η.app X y) (subcategoryDetectSetoid_natTrans η hxy)
        naturality := (descSubcategoryPresheafQuotient η hG).naturality } := rfl

/-- Evaluating `descSubcategoryPresheafQuotient η hG` on a quotient class `[x]` gives
`η.app X x`. -/
@[simp, grind =]
lemma descSubcategoryPresheafQuotient_app_mk {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w}
    (η : F ⟶ G) (hG : IsSubcategorySeparated D G) (X : Cᵒᵖ) (x : F.obj X) :
    (descSubcategoryPresheafQuotient η hG).app X
      (Quotient.mk (subcategoryDetectSetoid D F (unop X)) x) = η.app X x := rfl

/-- Precomposing `descSubcategoryPresheafQuotient η hG` with `toSubcategoryPresheafQuotientApp`
recovers `η`. -/
@[reassoc (attr := simp)]
lemma toSubcategoryPresheafQuotientApp_comp_desc {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w}
    (η : F ⟶ G) (hG : IsSubcategorySeparated D G) :
    toSubcategoryPresheafQuotientApp D F ≫ descSubcategoryPresheafQuotient η hG = η := rfl

/-- Precomposing `descSubcategoryPresheafQuotient η hG` with `(toSubcategoryPresheafQuotient D).app`
recovers `η`. -/
lemma toSubcategoryPresheafQuotient_comp_desc {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w}
    (η : F ⟶ G) (hG : IsSubcategorySeparated D G) :
    (toSubcategoryPresheafQuotient D).app F ≫ descSubcategoryPresheafQuotient η hG = η := rfl

/-- Uniqueness in the universal factorization property of
`(subcategoryPresheafQuotient D).obj F`. -/
theorem descSubcategoryPresheafQuotient_unique {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w}
    (η : F ⟶ G) (hG : IsSubcategorySeparated D G) {ξ : (subcategoryPresheafQuotient D).obj F ⟶ G}
    (hξ : (toSubcategoryPresheafQuotient D).app F ≫ ξ = η) :
    ξ = descSubcategoryPresheafQuotient η hG :=
  (cancel_epi ((toSubcategoryPresheafQuotient D).app F)).mp
    (hξ.trans (toSubcategoryPresheafQuotient_comp_desc η hG).symm)

/-- Every morphism `η : F ⟶ G` into a `D`-separated presheaf `G` factors uniquely through
`(toSubcategoryPresheafQuotient D).app F`. -/
theorem existsUnique_subcategoryPresheafQuotient_factorization {D : ObjectProperty C}
    {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G) (hG : IsSubcategorySeparated D G) :
    ∃! ξ : (subcategoryPresheafQuotient D).obj F ⟶ G,
      (toSubcategoryPresheafQuotient D).app F ≫ ξ = η :=
  ⟨descSubcategoryPresheafQuotient η hG, toSubcategoryPresheafQuotient_comp_desc η hG,
    fun _ hξ ↦ descSubcategoryPresheafQuotient_unique η hG hξ⟩

/-- Universal bijection between morphisms `(subcategoryPresheafQuotient D).obj F ⟶ G` and
`F ⟶ G` for any `D`-separated presheaf `G`. -/
def subcategoryPresheafQuotientHomEquiv {D : ObjectProperty C} (F : Cᵒᵖ ⥤ Type w)
    {G : Cᵒᵖ ⥤ Type w} (hG : IsSubcategorySeparated D G) :
    ((subcategoryPresheafQuotient D).obj F ⟶ G) ≃ (F ⟶ G) where
  toFun ξ := toSubcategoryPresheafQuotientApp D F ≫ ξ
  invFun η := descSubcategoryPresheafQuotient η hG
  left_inv _ := (descSubcategoryPresheafQuotient_unique _ hG rfl).symm
  right_inv _ := rfl

/-- Definitional unfolding of `subcategoryPresheafQuotientHomEquiv`. -/
lemma subcategoryPresheafQuotientHomEquiv_def {D : ObjectProperty C} (F : Cᵒᵖ ⥤ Type w)
    {G : Cᵒᵖ ⥤ Type w} (hG : IsSubcategorySeparated D G) :
    subcategoryPresheafQuotientHomEquiv F hG =
      { toFun := fun ξ ↦ toSubcategoryPresheafQuotientApp D F ≫ ξ
        invFun := fun η ↦ descSubcategoryPresheafQuotient η hG
        left_inv := (subcategoryPresheafQuotientHomEquiv F hG).left_inv
        right_inv := (subcategoryPresheafQuotientHomEquiv F hG).right_inv } := rfl

/-- The forward map of `subcategoryPresheafQuotientHomEquiv` precomposes with
`toSubcategoryPresheafQuotientApp D F`. -/
@[simp, grind =]
lemma subcategoryPresheafQuotientHomEquiv_apply {D : ObjectProperty C} (F : Cᵒᵖ ⥤ Type w)
    {G : Cᵒᵖ ⥤ Type w} (hG : IsSubcategorySeparated D G)
    (ξ : (subcategoryPresheafQuotient D).obj F ⟶ G) :
    subcategoryPresheafQuotientHomEquiv F hG ξ = toSubcategoryPresheafQuotientApp D F ≫ ξ := rfl

/-- The inverse map of `subcategoryPresheafQuotientHomEquiv` applies
`descSubcategoryPresheafQuotient`. -/
@[simp, grind =]
lemma subcategoryPresheafQuotientHomEquiv_symm_apply {D : ObjectProperty C} (F : Cᵒᵖ ⥤ Type w)
    {G : Cᵒᵖ ⥤ Type w} (hG : IsSubcategorySeparated D G) (η : F ⟶ G) :
    (subcategoryPresheafQuotientHomEquiv F hG).symm η = descSubcategoryPresheafQuotient η hG := rfl

/-- Antitone comparison natural transformation $\beta_{D_2} \Rightarrow \beta_{D_1}$ associated
to an inclusion of object properties $D_1 \le D_2$. -/
def subcategoryPresheafQuotientOfLE {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    subcategoryPresheafQuotient D₂ ⟶ subcategoryPresheafQuotient D₁ where
  app F := descSubcategoryPresheafQuotient (toSubcategoryPresheafQuotientApp D₁ F)
    ((isSubcategorySeparated_subcategoryPresheafQuotient_obj D₁ F).mono h)
  naturality _ _ _ := by ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional unfolding of `subcategoryPresheafQuotientOfLE`. -/
lemma subcategoryPresheafQuotientOfLE_def {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    (subcategoryPresheafQuotientOfLE h :
      (subcategoryPresheafQuotient D₂ : (Cᵒᵖ ⥤ Type w) ⥤ _) ⟶ _) =
      { app := fun F ↦ descSubcategoryPresheafQuotient (toSubcategoryPresheafQuotientApp D₁ F)
          ((isSubcategorySeparated_subcategoryPresheafQuotient_obj D₁ F).mono h)
        naturality := (subcategoryPresheafQuotientOfLE h).naturality } := rfl

/-- Evaluating `subcategoryPresheafQuotientOfLE h` on a `D₂`-quotient class yields its
`D₁`-quotient class. -/
@[simp, grind =]
lemma subcategoryPresheafQuotientOfLE_app_app_mk {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂)
    (F : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ) (x : F.obj X) :
    (((subcategoryPresheafQuotientOfLE h).app F).app X)
      (Quotient.mk (subcategoryDetectSetoid D₂ F (unop X)) x) =
      Quotient.mk (subcategoryDetectSetoid D₁ F (unop X)) x := rfl

/-- Precomposing `subcategoryPresheafQuotientOfLE h` with `toSubcategoryPresheafQuotient D₂`
yields `toSubcategoryPresheafQuotient D₁`. -/
@[reassoc (attr := simp)]
lemma toSubcategoryPresheafQuotient_comp_ofLE {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    toSubcategoryPresheafQuotient D₂ ≫ subcategoryPresheafQuotientOfLE h =
      toSubcategoryPresheafQuotient D₁ := rfl

/-- Uniqueness of the comparison natural transformation `subcategoryPresheafQuotientOfLE h`
among natural transformations commuting with `toSubcategoryPresheafQuotient`. -/
theorem subcategoryPresheafQuotientOfLE_unique {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂)
    {θ : subcategoryPresheafQuotient D₂ ⟶ subcategoryPresheafQuotient D₁}
    (hθ : toSubcategoryPresheafQuotient D₂ ≫ θ = toSubcategoryPresheafQuotient D₁) :
    θ = subcategoryPresheafQuotientOfLE h :=
  (cancel_epi (toSubcategoryPresheafQuotient D₂)).mp
    (hθ.trans (toSubcategoryPresheafQuotient_comp_ofLE h).symm)

/-- Identity comparison law for `subcategoryPresheafQuotientOfLE`. -/
@[simp]
theorem subcategoryPresheafQuotientOfLE_refl (D : ObjectProperty C) :
    subcategoryPresheafQuotientOfLE (le_refl D) = 𝟙 (subcategoryPresheafQuotient D) :=
  (subcategoryPresheafQuotientOfLE_unique (le_refl D) (Category.comp_id _)).symm

/-- Transitivity comparison law for `subcategoryPresheafQuotientOfLE`. -/
@[reassoc (attr := simp)]
theorem subcategoryPresheafQuotientOfLE_trans {D₁ D₂ D₃ : ObjectProperty C}
    (h₁₂ : D₁ ≤ D₂) (h₂₃ : D₂ ≤ D₃) :
    subcategoryPresheafQuotientOfLE h₂₃ ≫ subcategoryPresheafQuotientOfLE h₁₂ =
      subcategoryPresheafQuotientOfLE (h₁₂.trans h₂₃) := by
  refine subcategoryPresheafQuotientOfLE_unique (h₁₂.trans h₂₃) ?_
  rw [← Category.assoc, toSubcategoryPresheafQuotient_comp_ofLE,
    toSubcategoryPresheafQuotient_comp_ofLE]

/-- For `D₁ ≤ D₂`, the comparison map `(((subcategoryPresheafQuotientOfLE h).app F).app X)` is
surjective at every object `X : Cᵒᵖ`. -/
theorem surjective_subcategoryPresheafQuotientOfLE_app_app {D₁ D₂ : ObjectProperty C}
    (h : D₁ ≤ D₂) (F : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ) :
    Function.Surjective (((subcategoryPresheafQuotientOfLE h).app F).app X) :=
  fun q ↦ Quotient.inductionOn q fun x ↦
  ⟨Quotient.mk (subcategoryDetectSetoid D₂ F (unop X)) x, rfl⟩

/-- For `D₁ ≤ D₂`, `(subcategoryPresheafQuotientOfLE h).app F` is an epimorphism in
`Cᵒᵖ ⥤ Type w`. -/
instance instEpiSubcategoryPresheafQuotientOfLEApp {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂)
    (F : Cᵒᵖ ⥤ Type w) : Epi ((subcategoryPresheafQuotientOfLE h).app F) :=
  (NatTrans.epi_iff_epi_app _).mpr fun X ↦
    (epi_iff_surjective _).mpr (surjective_subcategoryPresheafQuotientOfLE_app_app h F X)

/-- For `D₁ ≤ D₂`, `subcategoryPresheafQuotientOfLE h` is an epimorphism of endofunctors. -/
instance instEpiSubcategoryPresheafQuotientOfLE {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    Epi (subcategoryPresheafQuotientOfLE h) :=
  (NatTrans.epi_iff_epi_app _).mpr fun F ↦ instEpiSubcategoryPresheafQuotientOfLEApp h F

/-- Every set-valued presheaf `F` is `⊤`-separated. -/
lemma isSubcategorySeparated_top (F : Cᵒᵖ ⥤ Type w) :
    IsSubcategorySeparated (⊤ : ObjectProperty C) F :=
  fun X _ _ hxy ↦ by simpa using hxy trivial (𝟙 X)

/-- For `D = ⊤`, `toSubcategoryPresheafQuotientApp ⊤ F` is a natural isomorphism. -/
instance instIsIsoToSubcategoryPresheafQuotientAppTop (F : Cᵒᵖ ⥤ Type w) :
    IsIso (toSubcategoryPresheafQuotientApp (⊤ : ObjectProperty C) F) := by
  rw [← toSubcategoryPresheafQuotient_app]
  exact (isSubcategorySeparated_iff_isIso_toSubcategoryPresheafQuotient_app ⊤ F).mp
    (isSubcategorySeparated_top F)

/-- For `D = ⊤`, `toSubcategoryPresheafQuotient ⊤` is a natural isomorphism of endofunctors. -/
instance instIsIsoToSubcategoryPresheafQuotientTop :
    IsIso (toSubcategoryPresheafQuotient (⊤ : ObjectProperty C) :
      𝟭 (Cᵒᵖ ⥤ Type w) ⟶ subcategoryPresheafQuotient ⊤) := by
  have : ∀ F : Cᵒᵖ ⥤ Type w,
      IsIso ((toSubcategoryPresheafQuotient (⊤ : ObjectProperty C)).app F) :=
    fun F ↦ instIsIsoToSubcategoryPresheafQuotientAppTop F
  exact NatIso.isIso_of_isIso_app (toSubcategoryPresheafQuotient (⊤ : ObjectProperty C))

/-- The canonical natural isomorphism $\mathrm{Id} \cong \beta_\top$ on `Cᵒᵖ ⥤ Type w`. -/
noncomputable def subcategoryPresheafQuotientTopIso :
    𝟭 (Cᵒᵖ ⥤ Type w) ≅ subcategoryPresheafQuotient (⊤ : ObjectProperty C) :=
  asIso (toSubcategoryPresheafQuotient (⊤ : ObjectProperty C))

/-- Definitional unfolding of `subcategoryPresheafQuotientTopIso`. -/
lemma subcategoryPresheafQuotientTopIso_def :
    subcategoryPresheafQuotientTopIso.{w} (C := C) =
      asIso (toSubcategoryPresheafQuotient (⊤ : ObjectProperty C)) := rfl

/-- The forward morphism of `subcategoryPresheafQuotientTopIso` is
`toSubcategoryPresheafQuotient ⊤`. -/
@[simp, grind =]
lemma subcategoryPresheafQuotientTopIso_hom :
    (subcategoryPresheafQuotientTopIso.{w} (C := C)).hom =
      toSubcategoryPresheafQuotient (⊤ : ObjectProperty C) := rfl

/-- For `D = ⊥`, every section set of `(subcategoryPresheafQuotient ⊥).obj F` is a subsingleton. -/
instance instSubsingletonSubcategoryPresheafQuotientBotObj (F : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ) :
    Subsingleton (((subcategoryPresheafQuotient (⊥ : ObjectProperty C)).obj F).obj X) :=
  ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    (quotient_subcategoryDetectSetoid_eq_iff ⊥ F (unop X) x y).mpr fun _ hY ↦ False.elim hY⟩

/-- For `D = ⊥`, whenever `F.obj X` is nonempty, `((subcategoryPresheafQuotient ⊥).obj F).obj X`
has a unique element. -/
@[instance_reducible]
noncomputable def uniqueSubcategoryPresheafQuotientBotObj (F : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ)
    [Nonempty (F.obj X)] :
    Unique (((subcategoryPresheafQuotient (⊥ : ObjectProperty C)).obj F).obj X) where
  default := Quotient.mk (subcategoryDetectSetoid ⊥ F (unop X)) (Classical.arbitrary (F.obj X))
  uniq _ := Subsingleton.elim _ _

end CategoryTheory

end SubcategorySeparationAndUniversalProperty

section ExactnessAndMonomorphismDetection

open CategoryTheory Limits Opposite

universe w' w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- If a presheaf morphism `η : F ⟶ G` is surjective at `X : Cᵒᵖ`, then its induced morphism on
$D$-detected quotients is also surjective at `X`. -/
theorem surjective_subcategoryPresheafQuotient_map_app (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Type w} {η : F ⟶ G} {X : Cᵒᵖ} (hη : Function.Surjective (η.app X)) :
    Function.Surjective (((subcategoryPresheafQuotient D).map η).app X) :=
  fun q ↦ Quotient.inductionOn q fun y ↦
  Exists.elim (hη y) fun x hx ↦ ⟨Quotient.mk (subcategoryDetectSetoid D F (unop X)) x, hx ▸ rfl⟩

/-- The quotient endofunctor `subcategoryPresheafQuotient D` preserves epimorphisms. -/
instance instPreservesEpimorphismsSubcategoryPresheafQuotient (D : ObjectProperty C) :
    (subcategoryPresheafQuotient D : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)).PreservesEpimorphisms where
  preserves η hη := (NatTrans.epi_iff_epi_app _).mpr fun X ↦
    (epi_iff_surjective _).mpr <| surjective_subcategoryPresheafQuotient_map_app D <|
        (epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app η).mp hη X)

private lemma injective_subcategoryPresheafQuotient_map_app_of_injective_on_prop
    {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w} {ν : F ⟶ G}
    (hν : ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y))) (X : Cᵒᵖ) :
    Function.Injective (((subcategoryPresheafQuotient D).map ν).app X) := by
  rcases X with ⟨X⟩
  refine fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ ?_
  have hrel := (quotient_subcategoryDetectSetoid_eq_iff D G X _ _).mp hxy
  refine (quotient_subcategoryDetectSetoid_eq_iff D F X x y).mpr fun Y hY u ↦ hν hY ?_
  have hx := ConcreteCategory.congr_hom (ν.naturality u.op) x
  have hy := ConcreteCategory.congr_hom (ν.naturality u.op) y
  simp only [ConcreteCategory.comp_apply] at hx hy
  rw [hx, hy]; exact hrel hY u

private lemma injective_app_of_injective_subcategoryPresheafQuotient_map_app
    {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w} {ν : F ⟶ G} {Y : C} (hY : D Y)
    (hν : Function.Injective (((subcategoryPresheafQuotient D).map ν).app (op Y))) :
    Function.Injective (ν.app (op Y)) := by
  intro x y hxy
  apply injective_toSubcategoryPresheafQuotient_app_app_of_prop F hY
  rw [toSubcategoryPresheafQuotient_app_app_apply, toSubcategoryPresheafQuotient_app_app_apply]
  apply hν
  rw [subcategoryPresheafQuotient_map_app_mk, subcategoryPresheafQuotient_map_app_mk, hxy]

/-- Objectwise injectivity of `(subcategoryPresheafQuotient D).map ν` holds if and only if
`ν.app (op Y)` is injective for every `Y : C` satisfying `D Y`. -/
lemma forall_injective_subcategoryPresheafQuotient_map_app_iff (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Type w} (ν : F ⟶ G) :
    (∀ X : Cᵒᵖ, Function.Injective (((subcategoryPresheafQuotient D).map ν).app X)) ↔
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) :=
  ⟨fun h _ hY ↦ injective_app_of_injective_subcategoryPresheafQuotient_map_app hY (h (op _)),
    fun h X ↦ injective_subcategoryPresheafQuotient_map_app_of_injective_on_prop h X⟩

/-- Monomorphism-detection theorem: `(subcategoryPresheafQuotient D).map ν` is a monomorphism in
`Cᵒᵖ ⥤ Type w` if and only if `ν.app (op Y)` is injective for every `Y : C` satisfying `D Y`. -/
theorem mono_subcategoryPresheafQuotient_map_iff (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Type w} (ν : F ⟶ G) : Mono ((subcategoryPresheafQuotient D).map ν) ↔
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  rw [NatTrans.mono_iff_mono_app]
  simp only [mono_iff_injective]
  exact forall_injective_subcategoryPresheafQuotient_map_app_iff D ν

private lemma mono_whiskerLeft_iff_forall_injective (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Type w} (ν : F ⟶ G) : Mono (Functor.whiskerLeft D.ι.op ν) ↔
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  rw [NatTrans.mono_iff_mono_app]
  simp only [mono_iff_injective, Functor.whiskerLeft_app]
  exact ⟨fun h Y hY ↦ h (op ⟨Y, hY⟩), fun h Z ↦ h (unop Z).property⟩

/-- `(subcategoryPresheafQuotient D).map ν` is a monomorphism in `Cᵒᵖ ⥤ Type w` if and only if
the restriction `Functor.whiskerLeft D.ι.op ν` is a monomorphism in
`D.FullSubcategoryᵒᵖ ⥤ Type w`. -/
theorem mono_subcategoryPresheafQuotient_map_iff_mono_whiskerLeft (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Type w} (ν : F ⟶ G) :
    Mono ((subcategoryPresheafQuotient D).map ν) ↔ Mono (Functor.whiskerLeft D.ι.op ν) := by
  rw [mono_subcategoryPresheafQuotient_map_iff, mono_whiskerLeft_iff_forall_injective]

/-- Four-way equivalence for monomorphism detection under $\beta_D$. -/
theorem subcategoryPresheafQuotient_map_mono_tfae (D : ObjectProperty C)
    {F G : Cᵒᵖ ⥤ Type w} (ν : F ⟶ G) : List.TFAE [Mono ((subcategoryPresheafQuotient D).map ν),
      ∀ X : Cᵒᵖ, Function.Injective (((subcategoryPresheafQuotient D).map ν).app X),
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)),
      Mono (Functor.whiskerLeft D.ι.op ν)] := by
  tfae_have 1 ↔ 3 := mono_subcategoryPresheafQuotient_map_iff D ν
  tfae_have 2 ↔ 3 := forall_injective_subcategoryPresheafQuotient_map_app_iff D ν
  tfae_have 4 ↔ 3 := mono_whiskerLeft_iff_forall_injective D ν
  tfae_finish

/-- Postcomposing `descSubcategoryPresheafQuotient ν hG` with `toSubcategoryPresheafQuotientApp`
recovers `(subcategoryPresheafQuotient D).map ν`. -/
@[reassoc (attr := simp)]
lemma descSubcategoryPresheafQuotient_comp_toApp {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w}
    (ν : F ⟶ G) (hG : IsSubcategorySeparated D G) :
    descSubcategoryPresheafQuotient ν hG ≫ toSubcategoryPresheafQuotientApp D G =
      (subcategoryPresheafQuotient D).map ν := by
  ext _ q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- When `G` is `D`-separated, the descended morphism
`descSubcategoryPresheafQuotient ν hG : (subcategoryPresheafQuotient D).obj F ⟶ G` is a
monomorphism if and only if `ν.app (op Y)` is injective for every `Y : C` satisfying `D Y`. -/
theorem mono_descSubcategoryPresheafQuotient_iff {D : ObjectProperty C} {F G : Cᵒᵖ ⥤ Type w}
    (ν : F ⟶ G) (hG : IsSubcategorySeparated D G) : Mono (descSubcategoryPresheafQuotient ν hG) ↔
      ∀ ⦃Y : C⦄, D Y → Function.Injective (ν.app (op Y)) := by
  have hIso : IsIso (toSubcategoryPresheafQuotientApp D G) := by
    rw [← toSubcategoryPresheafQuotient_app]
    exact (isSubcategorySeparated_iff_isIso_toSubcategoryPresheafQuotient_app D G).mp hG
  rw [← mono_subcategoryPresheafQuotient_map_iff D ν,
    ← descSubcategoryPresheafQuotient_comp_toApp ν hG]
  exact ⟨fun _ ↦ mono_comp _ _, fun h ↦ @mono_of_mono _ _ _ _ _
    (descSubcategoryPresheafQuotient ν hG) (toSubcategoryPresheafQuotientApp D G) h⟩

/-- The quotient endofunctor `subcategoryPresheafQuotient D` preserves monomorphisms. -/
instance instPreservesMonomorphismsSubcategoryPresheafQuotient (D : ObjectProperty C) :
    (subcategoryPresheafQuotient D : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)).PreservesMonomorphisms where
  preserves ν hν := (mono_subcategoryPresheafQuotient_map_iff D ν).mpr fun Y _ ↦
    (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app ν).mp hν (op Y))

private lemma mem_sections_discrete {J : Type w'} (G : Discrete J ⥤ Type w)
    (s : ∀ j : Discrete J, G.obj j) : s ∈ G.sections := by
  rintro ⟨j⟩ ⟨j'⟩ f
  obtain rfl : j = j' := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 (Discrete.mk j) := Subsingleton.elim _ _
  simp

/-- `subcategoryPresheafQuotient D` preserves arbitrary products indexed by `Discrete J`. -/
instance instPreservesLimitsOfShapeDiscreteSubcategoryPresheafQuotient (D : ObjectProperty C)
    (J : Type w') [HasLimitsOfShape (Discrete J) (Type w)] : PreservesLimitsOfShape (Discrete J)
      (subcategoryPresheafQuotient D : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)) := by
  refine preservesLimitsOfShape_of_evaluation _ (Discrete J) fun X ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  rcases X with ⟨X⟩
  rw [Types.isLimit_iff]
  intro s _
  have hcX := (Types.isLimit_iff (((evaluation Cᵒᵖ (Type w)).obj (op X)).mapCone c)).mp
    ⟨isLimitOfPreserves ((evaluation Cᵒᵖ (Type w)).obj (op X)) hc⟩
  obtain ⟨z, hz, -⟩ := hcX (fun j ↦ Quotient.out (s j))
    (mem_sections_discrete (K ⋙ (evaluation Cᵒᵖ (Type w)).obj (op X))
      (fun j ↦ Quotient.out (s j)))
  refine ⟨Quotient.mk (subcategoryDetectSetoid D c.pt X) z, fun j ↦ ?_, fun q hq ↦ ?_⟩
  · let πj : c.pt ⟶ K.obj j := c.π.app j
    have hmk := subcategoryPresheafQuotient_map_app_mk D πj (op X) z
    have hzj : (πj.app (op X)) z = Quotient.out (s j) := hz j
    exact hmk.trans ((congrArg (Quotient.mk _) hzj).trans (Quotient.out_eq (s j)))
  · refine Quotient.inductionOn q (fun w hw ↦ ?_) hq
    refine (quotient_subcategoryDetectSetoid_eq_iff D c.pt X w z).mpr fun Y hY u ↦ ?_
    have hcY := (Types.isLimit_iff (((evaluation Cᵒᵖ (Type w)).obj (op Y)).mapCone c)).mp
      ⟨isLimitOfPreserves ((evaluation Cᵒᵖ (Type w)).obj (op Y)) hc⟩
    obtain ⟨_, _, huniqY⟩ := hcY (fun j ↦ ((c.π.app j).app (op Y)) (c.pt.map u.op z))
      (mem_sections_discrete (K ⋙ (evaluation Cᵒᵖ (Type w)).obj (op Y))
        (fun j ↦ ((c.π.app j).app (op Y)) (c.pt.map u.op z)))
    have hw_eq : ∀ j : Discrete J,
        ((c.π.app j).app (op Y)) (c.pt.map u.op w) =
          ((c.π.app j).app (op Y)) (c.pt.map u.op z) := by
      intro j
      let πj : c.pt ⟶ K.obj j := c.π.app j
      have hnat_w := ConcreteCategory.congr_hom (πj.naturality u.op) w
      have hnat_z := ConcreteCategory.congr_hom (πj.naturality u.op) z
      simp only [ConcreteCategory.comp_apply] at hnat_w hnat_z
      have hqj : Quotient.mk (subcategoryDetectSetoid D (K.obj j) X) ((πj.app (op X)) w) =
          Quotient.mk (subcategoryDetectSetoid D (K.obj j) X) ((πj.app (op X)) z) := by
        have hwj : (((subcategoryPresheafQuotient D).map πj).app (op X))
            (Quotient.mk (subcategoryDetectSetoid D c.pt X) w) = s j := hw j
        rw [subcategoryPresheafQuotient_map_app_mk D πj (op X) w] at hwj
        have hzj : (πj.app (op X)) z = Quotient.out (s j) := hz j
        exact hwj.trans ((congrArg (Quotient.mk _) hzj).trans (Quotient.out_eq (s j))).symm
      exact hnat_w.trans (((quotient_subcategoryDetectSetoid_eq_iff D (K.obj j) X _ _).mp
        hqj hY u).trans hnat_z.symm)
    exact (huniqY (c.pt.map u.op w) hw_eq).trans (huniqY (c.pt.map u.op z) fun _ ↦ rfl).symm

/-- `subcategoryPresheafQuotient D` preserves finite products. -/
instance instPreservesFiniteProductsSubcategoryPresheafQuotient (D : ObjectProperty C) :
    PreservesFiniteProducts
      (subcategoryPresheafQuotient D : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)) where
  preserves _ := inferInstance

end CategoryTheory

end ExactnessAndMonomorphismDetection

section WalkingArrowSetWitness

open CategoryTheory Opposite

namespace CategoryTheory

/-- Idempotent collapse map on `Fin 3` identifying `0` and `1` while keeping `2` distinct. -/
def finThreeCollapse : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 2

/-- Definitional unfolding of `finThreeCollapse`. -/
lemma finThreeCollapse_def (i : Fin 3) :
    finThreeCollapse i = match i with | 0 => 0 | 1 => 0 | 2 => 2 := rfl

/-- `finThreeCollapse` fixes `0`. -/
@[simp, grind =]
lemma finThreeCollapse_zero : finThreeCollapse 0 = 0 := rfl

/-- `finThreeCollapse` sends `1` to `0`. -/
@[simp, grind =]
lemma finThreeCollapse_one : finThreeCollapse 1 = 0 := rfl

/-- `finThreeCollapse` fixes `2`. -/
@[simp, grind =]
lemma finThreeCollapse_two : finThreeCollapse 2 = 2 := rfl

/-- Finite-set presheaf on the walking arrow category `Fin 2` with section set `Fin 3` at both
objects and non-identity restriction `finThreeCollapse` along `0 ⟶ 1`. -/
def finTwoCollapseFintypePresheaf : (Fin 2)ᵒᵖ ⥤ FintypeCat where
  obj _ := FintypeCat.of (Fin 3)
  map {X Y} _ :=
    if unop Y = unop X then 𝟙 (FintypeCat.of (Fin 3)) else FintypeCat.homMk finThreeCollapse
  map_id _ := by simp
  map_comp {X Y Z} f g := by
    by_cases hYX : unop Y = unop X
    · simp only [hYX, ↓reduceIte, Category.id_comp]
    · by_cases hZY : unop Z = unop Y
      · simp only [hZY, hYX, ↓reduceIte, Category.comp_id]
      · have := lt_of_le_of_ne (leOfHom f.unop) hYX
        have := lt_of_le_of_ne (leOfHom g.unop) hZY
        omega

/-- Definitional unfolding of `finTwoCollapseFintypePresheaf`. -/
lemma finTwoCollapseFintypePresheaf_def :
    finTwoCollapseFintypePresheaf =
      { obj := fun _ ↦ FintypeCat.of (Fin 3)
        map := fun {X Y} _ ↦
          if unop Y = unop X then 𝟙 (FintypeCat.of (Fin 3))
          else FintypeCat.homMk finThreeCollapse
        map_id := finTwoCollapseFintypePresheaf.map_id
        map_comp := finTwoCollapseFintypePresheaf.map_comp } := rfl

/-- Object evaluation of `finTwoCollapseFintypePresheaf` is `FintypeCat.of (Fin 3)`. -/
@[simp, grind =]
lemma finTwoCollapseFintypePresheaf_obj (X : (Fin 2)ᵒᵖ) :
    finTwoCollapseFintypePresheaf.obj X = FintypeCat.of (Fin 3) := rfl

/-- Morphism evaluation of `finTwoCollapseFintypePresheaf` is the identity on equal endpoints and
`finThreeCollapse` otherwise. -/
@[simp, grind =]
lemma finTwoCollapseFintypePresheaf_map {X Y : (Fin 2)ᵒᵖ} (f : X ⟶ Y) :
    finTwoCollapseFintypePresheaf.map f =
      if unop Y = unop X then 𝟙 (FintypeCat.of (Fin 3))
      else FintypeCat.homMk finThreeCollapse := rfl

/-- Concrete set-valued presheaf on `(Fin 2)ᵒᵖ` witnessing strict subcategory collapse. -/
@[implicit_reducible]
def finTwoCollapsePresheaf : (Fin 2)ᵒᵖ ⥤ Type := finTwoCollapseFintypePresheaf ⋙ forget FintypeCat

/-- Definitional unfolding of `finTwoCollapsePresheaf`. -/
lemma finTwoCollapsePresheaf_def :
    finTwoCollapsePresheaf = finTwoCollapseFintypePresheaf ⋙ forget FintypeCat := rfl

/-- Object evaluation of `finTwoCollapsePresheaf` is `Fin 3`. -/
@[simp, grind =]
lemma finTwoCollapsePresheaf_obj (X : (Fin 2)ᵒᵖ) :
    finTwoCollapsePresheaf.obj X = (FintypeCat.of (Fin 3) : Type) := rfl

/-- The singleton object property `{0}` on the `[Nontrivial]` category `Fin 2`. -/
def finTwoZeroObjProp : ObjectProperty (Fin 2) := ObjectProperty.singleton (0 : Fin 2)

/-- Definitional unfolding of `finTwoZeroObjProp`. -/
lemma finTwoZeroObjProp_def : finTwoZeroObjProp = ObjectProperty.singleton (0 : Fin 2) := rfl

/-- Membership in `finTwoZeroObjProp` is equality with `0 : Fin 2`. -/
@[simp, grind =]
lemma finTwoZeroObjProp_iff (i : Fin 2) : finTwoZeroObjProp i ↔ i = 0 := by
  simp [finTwoZeroObjProp_def, eq_comm]

/-- `0 : Fin 2` satisfies `finTwoZeroObjProp`. -/
lemma finTwoZeroObjProp_zero : finTwoZeroObjProp 0 := by simp

/-- `1 : Fin 2` does not satisfy `finTwoZeroObjProp`. -/
lemma not_finTwoZeroObjProp_one : ¬ finTwoZeroObjProp 1 := by simp

/-- `finTwoZeroObjProp` strictly dominates `⊥` on `Fin 2`. -/
theorem bot_lt_finTwoZeroObjProp : (⊥ : ObjectProperty (Fin 2)) < finTwoZeroObjProp :=
  lt_iff_le_and_ne.mpr ⟨bot_le, fun h ↦ by
    have h0 : finTwoZeroObjProp 0 := finTwoZeroObjProp_zero
    rw [← h] at h0; exact h0⟩

/-- `finTwoZeroObjProp` is strictly below `⊤` on `Fin 2`. -/
theorem finTwoZeroObjProp_lt_top : finTwoZeroObjProp < (⊤ : ObjectProperty (Fin 2)) :=
  lt_iff_le_and_ne.mpr ⟨le_top, fun h ↦ by
    have h1 : (⊤ : ObjectProperty (Fin 2)) 1 := trivial
    rw [← h] at h1; exact not_finTwoZeroObjProp_one h1⟩

/-- The canonical projection
`(toSubcategoryPresheafQuotient finTwoZeroObjProp).app finTwoCollapsePresheaf` is genuinely
non-injective at `op 1` (identifying `0` and `1` in `Fin 3`). -/
theorem not_injective_toSubcategoryPresheafQuotient_finTwoCollapse : ¬ Function.Injective
      (((toSubcategoryPresheafQuotient finTwoZeroObjProp).app finTwoCollapsePresheaf).app
      (op (1 : Fin 2))) := by
  intro hinj
  let z0 : finTwoCollapsePresheaf.obj (op (1 : Fin 2)) := (0 : Fin 3)
  let z1 : finTwoCollapsePresheaf.obj (op (1 : Fin 2)) := (1 : Fin 3)
  have heq : (((toSubcategoryPresheafQuotient finTwoZeroObjProp).app finTwoCollapsePresheaf).app
      (op (1 : Fin 2))) z0 =
    (((toSubcategoryPresheafQuotient finTwoZeroObjProp).app finTwoCollapsePresheaf).app
      (op (1 : Fin 2))) z1 := by
    refine (quotient_subcategoryDetectSetoid_eq_iff finTwoZeroObjProp finTwoCollapsePresheaf 1
      z0 z1).mpr fun Y hY u ↦ ?_
    obtain rfl : Y = 0 := (finTwoZeroObjProp_iff Y).mp hY
    rfl
  have hval : (z0 : Fin 3).val = (z1 : Fin 3).val := congrArg Fin.val (hinj heq)
  exact absurd hval (by decide)

/-- Negative witness on a `[Nontrivial]` carrier: `finTwoCollapsePresheaf` is not
`finTwoZeroObjProp`-separated. -/
theorem not_isSubcategorySeparated_finTwoCollapsePresheaf :
    ¬ IsSubcategorySeparated finTwoZeroObjProp finTwoCollapsePresheaf := by
  intro hsep
  apply not_injective_toSubcategoryPresheafQuotient_finTwoCollapse
  intro x y hxy
  exact hsep 1 x y ((quotient_subcategoryDetectSetoid_eq_iff finTwoZeroObjProp
    finTwoCollapsePresheaf 1 x y).mp hxy)

/-- Genuine `[Nontrivial]` witness: the quotient section set at `op 1` of
`(subcategoryPresheafQuotient finTwoZeroObjProp).obj finTwoCollapsePresheaf` has at least two
distinct elements (`[0] ≠ [2]`). -/
scoped instance instNontrivialSubcategoryPresheafQuotientFinTwoCollapseObj : Nontrivial
      (((subcategoryPresheafQuotient finTwoZeroObjProp).obj finTwoCollapsePresheaf).obj
      (op (1 : Fin 2))) := by
  let z0 : finTwoCollapsePresheaf.obj (op (1 : Fin 2)) := (0 : Fin 3)
  let z2 : finTwoCollapsePresheaf.obj (op (1 : Fin 2)) := (2 : Fin 3)
  refine ⟨⟨Quotient.mk _ z0, Quotient.mk _ z2, fun h ↦ ?_⟩⟩
  have hrel := (quotient_subcategoryDetectSetoid_eq_iff finTwoZeroObjProp
    finTwoCollapsePresheaf 1 z0 z2).mp h
  have h01 := hrel finTwoZeroObjProp_zero (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hval : (finThreeCollapse 0).val = (finThreeCollapse 2).val := congrArg Fin.val h01
  exact absurd hval (by decide)

/-- Positive witness on a `[Nontrivial]` carrier: the nontrivial quotient presheaf
`(subcategoryPresheafQuotient finTwoZeroObjProp).obj finTwoCollapsePresheaf` is
`finTwoZeroObjProp`-separated. -/
theorem isSubcategorySeparated_subcategoryPresheafQuotient_finTwoCollapse :
    IsSubcategorySeparated finTwoZeroObjProp
      ((subcategoryPresheafQuotient finTwoZeroObjProp).obj finTwoCollapsePresheaf) :=
  isSubcategorySeparated_subcategoryPresheafQuotient_obj finTwoZeroObjProp finTwoCollapsePresheaf

end CategoryTheory

end WalkingArrowSetWitness
