module

public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import TauCeti.CategoryTheory.Enriched.OppositeFunctor

/-!
# Well-Pointed Monoidal Bases, Enriched Representable Functors, and Faithful Enriched Functors

This module develops foundational infrastructure for enriched categories over a monoidal or
monoidal closed base category `V`:

1. **Well-pointed monoidal categories, `U`-discrete units, and constructs with function spaces**
   (`CategoryTheory.IsWellPointed`, `CategoryTheory.IsUDiscreteUnit`,
   `CategoryTheory.IsFunctionSpaceConstruct`, `CategoryTheory.uDiscreteCoyonedaIso`,
   `CategoryTheory.IsFunctionSpaceConstruct.ihomEquiv`) and witnesses on `Type u` and `(Type 0)ᵒᵖ`.
2. **Contravariant enriched hom functors, whiskering bridges, and representable `V`-functors**
   (`CategoryTheory.eYoneda`, `CategoryTheory.eHomEquiv_comp_eHomWhiskerLeft`,
   `CategoryTheory.eHomEquiv_comp_eHomWhiskerRight`, `CategoryTheory.eHomWhiskerLeft_op`,
   `CategoryTheory.eHomWhiskerRight_op`, `CategoryTheory.enrichedCoyoneda`,
   `CategoryTheory.enrichedYoneda`).
3. **`V`-faithful and `V`-fully-faithful `V`-functors and unique factorization**
   (`CategoryTheory.EnrichedFunctor.IsFaithful`, `CategoryTheory.EnrichedFunctor.IsFullyFaithful`,
   `CategoryTheory.EnrichedFunctor.IsFaithful.faithful_forget`,
   `CategoryTheory.EnrichedFunctor.liftOfFaithful`,
   `CategoryTheory.EnrichedFunctor.existsUnique_of_isFaithful`) and witnesses over `Type 0`.

## Main declarations

- `CategoryTheory.IsWellPointed`, `CategoryTheory.IsWellPointed.hom_ext`,
  `CategoryTheory.isWellPointed_iff_forall_hom_ext`
- `CategoryTheory.IsUDiscreteUnit`, `CategoryTheory.uDiscreteHomEquiv`,
  `CategoryTheory.uDiscreteCoyonedaIso`, `CategoryTheory.uDiscreteCoyonedaIsoOfUnique`,
  `CategoryTheory.IsUDiscreteUnit.isWellPointed`
- `CategoryTheory.IsFunctionSpaceConstruct`, `CategoryTheory.IsFunctionSpaceConstruct.coyonedaIso`,
  `CategoryTheory.IsFunctionSpaceConstruct.isWellPointed`,
  `CategoryTheory.IsFunctionSpaceConstruct.ihomEquiv`
- `CategoryTheory.eYoneda`, `CategoryTheory.enrichedCoyoneda`, `CategoryTheory.enrichedYoneda`
- `CategoryTheory.EnrichedFunctor.IsFaithful`, `CategoryTheory.EnrichedFunctor.IsFullyFaithful`,
  `CategoryTheory.EnrichedFunctor.liftOfFaithful`,
  `CategoryTheory.EnrichedFunctor.existsUnique_of_isFaithful`
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory MonoidalCategory BraidedCategory Opposite
open scoped MonoidalClosed

section WellPointedMonoidal

universe w v' u'

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]

/-- A monoidal category `V` is *well-pointed* if `coyoneda.obj (op (𝟙_ V))` is faithful. -/
def IsWellPointed : Prop := (coyoneda.obj (op (𝟙_ V))).Faithful

/-- Definitional characterization of `IsWellPointed V` as faithfulness of
`coyoneda.obj (op (𝟙_ V))`. -/
@[simp, grind =] lemma isWellPointed_iff :
    IsWellPointed V ↔ (coyoneda.obj (op (𝟙_ V))).Faithful := Iff.rfl

/-- The monoidal unit `𝟙_ V` is *`U`-discrete* for `U : V ⥤ Type w` if `f ↦ U.map f` on
`(𝟙_ V ⟶ X) → (U.obj (𝟙_ V) ⟶ U.obj X)` is bijective for every `X : V`. -/
def IsUDiscreteUnit (U : V ⥤ Type w) : Prop :=
  ∀ X : V, Function.Bijective (fun f : 𝟙_ V ⟶ X ↦ U.map f)

/-- Definitional characterization of `IsUDiscreteUnit V U`. -/
@[grind =] lemma isUDiscreteUnit_iff (U : V ⥤ Type w) :
    IsUDiscreteUnit V U ↔ ∀ X : V, Function.Bijective (fun f : 𝟙_ V ⟶ X ↦ U.map f) := Iff.rfl

/-- A pair `(V, U)` is a *construct with function spaces* (over a monoidal closed `V`) if `U` is
faithful, `U.obj (𝟙_ V)` is a singleton type (`Subsingleton` and `Nonempty`), and `𝟙_ V` is
`U`-discrete. -/
def IsFunctionSpaceConstruct (U : V ⥤ Type v') : Prop :=
  U.Faithful ∧ Subsingleton (U.obj (𝟙_ V)) ∧ Nonempty (U.obj (𝟙_ V)) ∧ IsUDiscreteUnit V U

/-- Definitional characterization of `IsFunctionSpaceConstruct V U`. -/
@[grind =] lemma isFunctionSpaceConstruct_iff (U : V ⥤ Type v') :
    IsFunctionSpaceConstruct V U ↔
      U.Faithful ∧ Subsingleton (U.obj (𝟙_ V)) ∧ Nonempty (U.obj (𝟙_ V)) ∧
        IsUDiscreteUnit V U := Iff.rfl

variable {V}

/-- Global element extensionality in a well-pointed monoidal category. -/
lemma IsWellPointed.hom_ext (hV : IsWellPointed V) {X Y : V} {f g : X ⟶ Y}
    (h : ∀ x : 𝟙_ V ⟶ X, x ≫ f = x ≫ g) : f = g := by
  have : (coyoneda.obj (op (𝟙_ V))).Faithful := hV
  exact (coyoneda.obj (op (𝟙_ V))).map_injective (by ext x; exact h x)

/-- A monoidal category satisfying global-element extensionality is well-pointed. -/
lemma IsWellPointed.of_hom_ext
    (h : ∀ {X Y : V} {f g : X ⟶ Y}, (∀ x : 𝟙_ V ⟶ X, x ≫ f = x ≫ g) → f = g) :
    IsWellPointed V where
  map_injective hfg := h fun x ↦ ConcreteCategory.congr_hom hfg x

/-- Well-pointedness of `V` is equivalent to global-element extensionality. -/
lemma isWellPointed_iff_forall_hom_ext :
    IsWellPointed V ↔
      ∀ {X Y : V} (f g : X ⟶ Y), (∀ x : 𝟙_ V ⟶ X, x ≫ f = x ≫ g) → f = g :=
  ⟨fun hV _ _ _ _ h ↦ hV.hom_ext h, fun h ↦ IsWellPointed.of_hom_ext fun hfg ↦ h _ _ hfg⟩

/-- `U`-discreteness of the monoidal unit transfers across a natural isomorphism. -/
lemma IsUDiscreteUnit.of_iso {U U' : V ⥤ Type w} (hU : IsUDiscreteUnit V U) (e : U ≅ U') :
    IsUDiscreteUnit V U' := by
  intro X
  have hcomp : (fun f : 𝟙_ V ⟶ X ↦ U'.map f) =
      ((e.app (𝟙_ V)).homCongr (e.app X)) ∘ (fun f : 𝟙_ V ⟶ X ↦ U.map f) := by
    ext f p; simp [Iso.homCongr_apply]
  exact hcomp ▸ ((e.app (𝟙_ V)).homCongr (e.app X)).bijective.comp (hU X)

/-- `U`-discreteness of the monoidal unit is invariant under natural isomorphism. -/
lemma isUDiscreteUnit_congr {U U' : V ⥤ Type w} (e : U ≅ U') :
    IsUDiscreteUnit V U ↔ IsUDiscreteUnit V U' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Evaluating `U.map f` at the unique element `p₀ : U.obj (𝟙_ V)` is bijective when `𝟙_ V` is
`U`-discrete. -/
lemma IsUDiscreteUnit.bijective_eval {U : V ⥤ Type w} (hU : IsUDiscreteUnit V U)
    (p₀ : U.obj (𝟙_ V)) (hp₀ : ∀ p : U.obj (𝟙_ V), p = p₀) (X : V) :
    Function.Bijective (fun f : 𝟙_ V ⟶ X ↦ U.map f p₀) := by
  have heval : Function.Bijective (fun g : U.obj (𝟙_ V) ⟶ U.obj X ↦ g p₀) :=
    ⟨fun g₁ g₂ hg ↦ by ext p; rw [hp₀ p]; exact hg, fun y ↦ ⟨↾fun _ ↦ y, rfl⟩⟩
  exact heval.comp (hU X)

/-- Canonical bijection `(𝟙_ V ⟶ X) ≃ U.obj X` sending `f` to `U.map f p₀` for a `U`-discrete
unit with unique element `p₀`. -/
noncomputable def uDiscreteHomEquiv {U : V ⥤ Type w} (hU : IsUDiscreteUnit V U)
    (p₀ : U.obj (𝟙_ V)) (hp₀ : ∀ p : U.obj (𝟙_ V), p = p₀) (X : V) : (𝟙_ V ⟶ X) ≃ U.obj X :=
  Equiv.ofBijective (fun f ↦ U.map f p₀) (hU.bijective_eval p₀ hp₀ X)

/-- Forward evaluation of `uDiscreteHomEquiv hU p₀ hp₀ X` on `f : 𝟙_ V ⟶ X`. -/
@[simp, grind =] lemma uDiscreteHomEquiv_apply {U : V ⥤ Type w} {hU : IsUDiscreteUnit V U}
    {p₀ : U.obj (𝟙_ V)} {hp₀ : ∀ p : U.obj (𝟙_ V), p = p₀} {X : V} (f : 𝟙_ V ⟶ X) :
    uDiscreteHomEquiv hU p₀ hp₀ X f = U.map f p₀ := rfl

/-- Applying `U.map` to `(uDiscreteHomEquiv hU p₀ hp₀ X).symm y` at `p₀` recovers `y`. -/
@[simp, grind =] lemma uDiscreteHomEquiv_symm_map_apply {U : V ⥤ Type w} {hU : IsUDiscreteUnit V U}
    {p₀ : U.obj (𝟙_ V)} {hp₀ : ∀ p : U.obj (𝟙_ V), p = p₀} {X : V} (y : U.obj X) :
    U.map ((uDiscreteHomEquiv hU p₀ hp₀ X).symm y) p₀ = y :=
  (uDiscreteHomEquiv hU p₀ hp₀ X).apply_symm_apply y

/-- Canonical natural isomorphism `coyoneda.obj (op (𝟙_ V)) ≅ U` sending `f : 𝟙_ V ⟶ X` to
`U.map f p₀` for a `U`-discrete unit with unique element `p₀`. -/
noncomputable def uDiscreteCoyonedaIso {U : V ⥤ Type v'} (hU : IsUDiscreteUnit V U)
    (p₀ : U.obj (𝟙_ V)) (hp₀ : ∀ p : U.obj (𝟙_ V), p = p₀) : coyoneda.obj (op (𝟙_ V)) ≅ U :=
  NatIso.ofComponents (fun X ↦ (uDiscreteHomEquiv hU p₀ hp₀ X).toIso) fun g ↦ by
    ext f; simp [uDiscreteHomEquiv_apply]

/-- Forward component of `uDiscreteCoyonedaIso hU p₀ hp₀` at `X` evaluated on `f : 𝟙_ V ⟶ X`. -/
@[simp, grind =] lemma uDiscreteCoyonedaIso_hom_app_apply {U : V ⥤ Type v'}
    {hU : IsUDiscreteUnit V U} {p₀ : U.obj (𝟙_ V)} {hp₀ : ∀ p : U.obj (𝟙_ V), p = p₀}
    (X : V) (f : 𝟙_ V ⟶ X) :
    (uDiscreteCoyonedaIso hU p₀ hp₀).hom.app X f = U.map f p₀ := rfl

/-- Inverse component of `uDiscreteCoyonedaIso hU p₀ hp₀` at `X` evaluated on `y : U.obj X`. -/
@[simp, grind =] lemma uDiscreteCoyonedaIso_inv_app_apply {U : V ⥤ Type v'}
    {hU : IsUDiscreteUnit V U} {p₀ : U.obj (𝟙_ V)} {hp₀ : ∀ p : U.obj (𝟙_ V), p = p₀}
    (X : V) (y : U.obj X) :
    (uDiscreteCoyonedaIso hU p₀ hp₀).inv.app X y = (uDiscreteHomEquiv hU p₀ hp₀ X).symm y := rfl

/-- Canonical natural isomorphism `coyoneda.obj (op (𝟙_ V)) ≅ U` when `𝟙_ V` is `U`-discrete and
`U.obj (𝟙_ V)` carries a `Unique` instance. -/
noncomputable def uDiscreteCoyonedaIsoOfUnique {U : V ⥤ Type v'} (hU : IsUDiscreteUnit V U)
    [Unique (U.obj (𝟙_ V))] : coyoneda.obj (op (𝟙_ V)) ≅ U :=
  uDiscreteCoyonedaIso hU default Unique.eq_default

/-- Forward component of `uDiscreteCoyonedaIsoOfUnique hU` at `X` evaluated on `f : 𝟙_ V ⟶ X`. -/
@[simp, grind =] lemma uDiscreteCoyonedaIsoOfUnique_hom_app_apply {U : V ⥤ Type v'}
    {hU : IsUDiscreteUnit V U} [Unique (U.obj (𝟙_ V))] (X : V) (f : 𝟙_ V ⟶ X) :
    (uDiscreteCoyonedaIsoOfUnique hU).hom.app X f = U.map f default := rfl

/-- If `𝟙_ V` is `U`-discrete for a faithful functor `U : V ⥤ Type w` with nonempty `U.obj (𝟙_ V)`,
then `V` is well-pointed. -/
lemma IsUDiscreteUnit.isWellPointed {U : V ⥤ Type w} (hU : IsUDiscreteUnit V U)
    [U.Faithful] [Nonempty (U.obj (𝟙_ V))] : IsWellPointed V where
  map_injective hfg := U.map_injective <| by
    obtain ⟨p₀⟩ := ‹Nonempty (U.obj (𝟙_ V))›
    ext a
    obtain ⟨x, hx⟩ := (hU _).2 (↾fun _ ↦ a)
    have hx₀ : U.map x p₀ = a := ConcreteCategory.congr_hom hx p₀
    have hfgx := ConcreteCategory.congr_hom hfg x
    simpa [hx₀] using ConcreteCategory.congr_hom (congrArg U.map hfgx) p₀

/-- The underlying functor `U` of a construct with function spaces `(V, U)` is faithful. -/
lemma IsFunctionSpaceConstruct.faithful {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) : U.Faithful := hU.1

/-- `U.obj (𝟙_ V)` is a subsingleton for a construct with function spaces `(V, U)`. -/
lemma IsFunctionSpaceConstruct.subsingleton_unit {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) : Subsingleton (U.obj (𝟙_ V)) := hU.2.1

/-- `U.obj (𝟙_ V)` is nonempty for a construct with function spaces `(V, U)`. -/
lemma IsFunctionSpaceConstruct.nonempty_unit {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) : Nonempty (U.obj (𝟙_ V)) := hU.2.2.1

/-- The monoidal unit `𝟙_ V` is `U`-discrete for a construct with function spaces `(V, U)`. -/
lemma IsFunctionSpaceConstruct.isUDiscreteUnit {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) : IsUDiscreteUnit V U := hU.2.2.2

/-- The unique basepoint of `U.obj (𝟙_ V)` for a construct with function spaces. -/
noncomputable def IsFunctionSpaceConstruct.unitPt {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) : U.obj (𝟙_ V) := hU.nonempty_unit.some

/-- Every element of `U.obj (𝟙_ V)` equals `hU.unitPt`. -/
lemma IsFunctionSpaceConstruct.eq_unitPt {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) (p : U.obj (𝟙_ V)) : p = hU.unitPt :=
  @Subsingleton.elim _ hU.subsingleton_unit p hU.unitPt

/-- Canonical natural isomorphism `U ≅ coyoneda.obj (op (𝟙_ V))` for a construct with function
spaces `(V, U)`. -/
noncomputable def IsFunctionSpaceConstruct.coyonedaIso {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) : U ≅ coyoneda.obj (op (𝟙_ V)) :=
  (uDiscreteCoyonedaIso hU.isUDiscreteUnit hU.unitPt hU.eq_unitPt).symm

/-- Inverse component of `hU.coyonedaIso` at `A` evaluated on `f : 𝟙_ V ⟶ A`. -/
@[simp, grind =] lemma IsFunctionSpaceConstruct.coyonedaIso_inv_app_apply {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) (A : V) (f : 𝟙_ V ⟶ A) :
    hU.coyonedaIso.inv.app A f = U.map f hU.unitPt := rfl

/-- Every construct with function spaces `(V, U)` implies that `V` is well-pointed. -/
lemma IsFunctionSpaceConstruct.isWellPointed {U : V ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct V U) : IsWellPointed V := by
  have : U.Faithful := hU.faithful
  have : Nonempty (U.obj (𝟙_ V)) := hU.nonempty_unit
  exact hU.isUDiscreteUnit.isWellPointed

end WellPointedMonoidal

section FunctionSpaceClosed

universe v' u'

variable {X : Type u'} [Category.{v'} X] [MonoidalCategory X] [MonoidalClosed X]

/-- Canonical bijection `(A ⟶ B) ≃ U.obj ((ihom A).obj B)` for a construct with function spaces
`(X, U)` on a monoidal closed category `X`. -/
noncomputable def IsFunctionSpaceConstruct.ihomEquiv {U : X ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct X U) (A B : X) : (A ⟶ B) ≃ U.obj ((ihom A).obj B) :=
  MonoidalClosed.curryHomEquiv'.trans
    (uDiscreteHomEquiv hU.isUDiscreteUnit hU.unitPt hU.eq_unitPt ((ihom A).obj B))

/-- Forward evaluation of `hU.ihomEquiv A B` on `f : A ⟶ B`. -/
@[simp, grind =] lemma IsFunctionSpaceConstruct.ihomEquiv_apply {U : X ⥤ Type v'}
    (hU : IsFunctionSpaceConstruct X U) {A B : X} (f : A ⟶ B) :
    hU.ihomEquiv A B f = U.map (MonoidalClosed.curry' f) hU.unitPt := rfl

end FunctionSpaceClosed

section TypeWellPointed

universe u

/-- The monoidal unit `𝟙_ (Type u)` is discrete with respect to `𝟭 (Type u)`. -/
lemma isUDiscreteUnit_id_type : IsUDiscreteUnit (Type u) (𝟭 (Type u)) :=
  fun _ ↦ Function.bijective_id

/-- `(Type u, 𝟭 (Type u))` is a construct with function spaces. -/
lemma isFunctionSpaceConstruct_id_type : IsFunctionSpaceConstruct (Type u) (𝟭 (Type u)) :=
  ⟨inferInstance, ⟨fun p q ↦ ConcreteCategory.congr_hom
    (CartesianMonoidalCategory.toUnit_unique (↾fun _ : PUnit.{u + 1} ↦ p)
      (↾fun _ : PUnit.{u + 1} ↦ q)) PUnit.unit⟩,
    ⟨CartesianMonoidalCategory.toUnit PUnit PUnit.unit⟩, isUDiscreteUnit_id_type⟩

/-- The Cartesian monoidal category `Type u` is well-pointed. -/
lemma isWellPointed_type : IsWellPointed (Type u) :=
  isFunctionSpaceConstruct_id_type.isWellPointed

end TypeWellPointed

section EnrichedWhiskeringAndRepresentable

universe v' v u u'

section OrdinaryBridge

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
variable {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory V C]

/-- Contravariant enriched hom functor `Cᵒᵖ ⥤ V` sending `op X` to `X ⟶[V] Y` and `f.op`
(for `f : X ⟶ X'`) to `eHomWhiskerRight V f Y`. -/
def eYoneda (Y : C) : Cᵒᵖ ⥤ V := (eHomFunctor V C).flip.obj Y

/-- Definitional formula for `eYoneda V Y` as `(eHomFunctor V C).flip.obj Y`. -/
lemma eYoneda_def (Y : C) : eYoneda V Y = (eHomFunctor V C).flip.obj Y := rfl

/-- Object action of `eCoyoneda V A` sends `B` to `A ⟶[V] B`. -/
lemma eCoyoneda_obj (A B : C) : (eCoyoneda V A).obj B = (A ⟶[V] B) := rfl

/-- Morphism action of `eCoyoneda V A` sends `f` to `eHomWhiskerLeft V A f`. -/
lemma eCoyoneda_map (A : C) {B₁ B₂ : C} (f : B₁ ⟶ B₂) :
    (eCoyoneda V A).map f = eHomWhiskerLeft V A f := rfl

/-- Object action of `eYoneda V B` sends `A : Cᵒᵖ` to `A.unop ⟶[V] B`. -/
@[simp, grind =] lemma eYoneda_obj (A : Cᵒᵖ) (B : C) :
    (eYoneda V B).obj A = (A.unop ⟶[V] B) := rfl

/-- Morphism action of `eYoneda V B` sends `f.op` to `eHomWhiskerRight V f B`. -/
@[simp, grind =] lemma eYoneda_map {A₁ A₂ : C} (f : A₁ ⟶ A₂) (B : C) :
    (eYoneda V B).map f.op = eHomWhiskerRight V f B := rfl

/-- Post-composing `eHomEquiv V f` with `eHomWhiskerLeft V A m` corresponds to `f ≫ m` in `C`. -/
@[reassoc (attr := simp)]
lemma eHomEquiv_comp_eHomWhiskerLeft {A B₁ B₂ : C} (f : A ⟶ B₁) (m : B₁ ⟶ B₂) :
    eHomEquiv V f ≫ eHomWhiskerLeft V A m = eHomEquiv V (f ≫ m) := by
  dsimp [eHomWhiskerLeft]
  rw [eHomEquiv_comp, tensorHom_def_assoc, rightUnitor_inv_naturality_assoc, unitors_inv_equal]
attribute [grind =] eHomEquiv_comp_eHomWhiskerLeft eHomEquiv_comp_eHomWhiskerLeft_assoc

/-- Post-composing `eHomEquiv V g` with `eHomWhiskerRight V e B` corresponds to `e ≫ g` in `C`. -/
@[reassoc (attr := simp)]
lemma eHomEquiv_comp_eHomWhiskerRight {A₁ A₂ B : C} (e : A₁ ⟶ A₂) (g : A₂ ⟶ B) :
    eHomEquiv V g ≫ eHomWhiskerRight V e B = eHomEquiv V (e ≫ g) := by
  dsimp [eHomWhiskerRight]
  rw [eHomEquiv_comp, tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]
attribute [grind =] eHomEquiv_comp_eHomWhiskerRight eHomEquiv_comp_eHomWhiskerRight_assoc

/-- Left-whiskering in `Cᵒᵖ` by `op B` along `e.op` equals right-whiskering along `e` by `B`. -/
@[simp, grind =]
lemma eHomWhiskerLeft_op [BraidedCategory V] {A₁ A₂ : C} (e : A₁ ⟶ A₂) (B : C) :
    eHomWhiskerLeft V (op B) e.op = eHomWhiskerRight V e B := by
  dsimp [eHomWhiskerLeft, eHomWhiskerRight, EnrichedCategory.Hom, EnrichedCategory.opposite,
    EnrichedOrdinaryCategory.homEquiv, EnrichedOrdinaryCategory.opposite, eHomEquiv]
  rw [eComp_op_eq, braiding_naturality_right_assoc, braiding_tensorUnit_right,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Right-whiskering in `Cᵒᵖ` along `m.op` by `op A` equals left-whiskering by `A` along `m`. -/
@[simp, grind =]
lemma eHomWhiskerRight_op [BraidedCategory V] (A : C) {B₁ B₂ : C} (m : B₁ ⟶ B₂) :
    eHomWhiskerRight V m.op (op A) = eHomWhiskerLeft V A m := by
  dsimp [eHomWhiskerLeft, eHomWhiskerRight, EnrichedCategory.Hom, EnrichedCategory.opposite,
    EnrichedOrdinaryCategory.homEquiv, EnrichedOrdinaryCategory.opposite, eHomEquiv]
  rw [eComp_op_eq, braiding_naturality_left_assoc, braiding_tensorUnit_left,
    Category.assoc, Iso.inv_hom_id_assoc]

end OrdinaryBridge

section RepresentableClosed

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V] [MonoidalClosed V]
variable {C : Type u} [EnrichedCategory V C]

/-- Covariant representable `V`-functor `enrichedCoyoneda V A : EnrichedFunctor V C V` sending `B`
to `A ⟶[V] B` and currying `eComp V A B₁ B₂` on hom-objects. -/
noncomputable def enrichedCoyoneda (A : C) : EnrichedFunctor V C V where
  obj B := A ⟶[V] B
  map B₁ B₂ := MonoidalClosed.curry (eComp V A B₁ B₂)
  map_id B := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry,
      ← cancel_epi (ρ_ (A ⟶[V] B)).inv, Iso.inv_hom_id, e_comp_id]
  map_comp B₁ B₂ B₃ := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_comp,
      MonoidalClosed.comp_eq, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.compTranspose_eq, tensorHom_def]
    dsimp only [MonoidalClosed.enrichedCategorySelf_hom]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      associator_inv_naturality_middle_assoc, ← whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← e_assoc]

/-- Object action of `enrichedCoyoneda V A` sends `B` to `A ⟶[V] B`. -/
@[simp, grind =] lemma enrichedCoyoneda_obj (A B : C) :
    (enrichedCoyoneda V A).obj B = (A ⟶[V] B) := rfl

/-- Hom-object action of `enrichedCoyoneda V A` curries `eComp V A B₁ B₂`. -/
@[simp, grind =] lemma enrichedCoyoneda_map (A B₁ B₂ : C) :
    (enrichedCoyoneda V A).map B₁ B₂ = MonoidalClosed.curry (eComp V A B₁ B₂) := rfl

/-- Contravariant representable `V`-functor `enrichedYoneda V B : EnrichedFunctor V Cᵒᵖ V` defined
as `enrichedCoyoneda V (op B)` over a braided monoidal closed category `V`. -/
noncomputable def enrichedYoneda [BraidedCategory V] (B : C) : EnrichedFunctor V Cᵒᵖ V :=
  enrichedCoyoneda V (op B)

/-- Definitional formula for `enrichedYoneda V B` as `enrichedCoyoneda V (op B)`. -/
lemma enrichedYoneda_def [BraidedCategory V] (B : C) :
    enrichedYoneda V B = enrichedCoyoneda V (op B) := rfl

/-- Object action of `enrichedYoneda V B` sends `A : Cᵒᵖ` to `op B ⟶[V] A`. -/
@[simp, grind =] lemma enrichedYoneda_obj [BraidedCategory V] (B : C) (A : Cᵒᵖ) :
    (enrichedYoneda V B).obj A = (op B ⟶[V] A) := rfl

/-- Hom-object action of `enrichedYoneda V B` curries `eComp V (op B) A₁ A₂`. -/
@[simp, grind =] lemma enrichedYoneda_map [BraidedCategory V] (B : C) (A₁ A₂ : Cᵒᵖ) :
    (enrichedYoneda V B).map A₁ A₂ = MonoidalClosed.curry (eComp V (op B) A₁ A₂) := rfl

end RepresentableClosed

end EnrichedWhiskeringAndRepresentable

namespace EnrichedFunctor

universe v' u₁ u₂ u₃ u'

section Transport

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V]

/-- Congruence lemma for the action of a `V`-functor on objects. -/
lemma congr_obj {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F G : EnrichedFunctor V A B} (h : F = G) (x : A) : F.obj x = G.obj x :=
  congrArg (fun K : EnrichedFunctor V A B ↦ K.obj x) h

/-- Congruence lemma for the action of a `V`-functor on hom-objects. -/
lemma congr_map {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F G : EnrichedFunctor V A B} (h : F = G) (x y : A) :
    F.map x y = G.map x y ≫
      eqToHom (congrArg₂ (fun b₁ b₂ : B ↦ (b₁ ⟶[V] b₂))
        (congr_obj h.symm x) (congr_obj h.symm y)) := by subst h; simp

/-- Naturality of `eqToHom` with respect to the hom-object action of a `V`-functor. -/
@[reassoc]
lemma eqToHom_map {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) {x x' y y' : A} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) hx hy) ≫ F.map x' y' =
      F.map x y ≫
        eqToHom (congrArg₂ (fun b₁ b₂ : B ↦ (b₁ ⟶[V] b₂))
          (congrArg F.obj hx) (congrArg F.obj hy)) := by subst hx hy; simp

/-- Compatibility of `eId` with `eqToHom` transport along an equality of objects. -/
@[reassoc]
lemma eId_eqToHom {C : Type u₁} [EnrichedCategory V C] {c₁ c₂ : C} (h : c₁ = c₂) :
    eId V c₁ ≫ eqToHom (congrArg₂ (fun x y : C ↦ (x ⟶[V] y)) h h) = eId V c₂ := by subst h; simp

/-- Compatibility of `eComp` with tensor products of `eqToHom` morphisms along object equalities. -/
@[reassoc]
lemma eqToHom_tensor_eComp {C : Type u₁} [EnrichedCategory V C] {x₁ y₁ z₁ x₂ y₂ z₂ : C}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) :
    (eqToHom (congrArg₂ (fun a b : C ↦ (a ⟶[V] b)) hx hy) ⊗ₘ
        eqToHom (congrArg₂ (fun a b : C ↦ (a ⟶[V] b)) hy hz)) ≫ eComp V x₂ y₂ z₂ =
      eComp V x₁ y₁ z₁ ≫ eqToHom (congrArg₂ (fun a b : C ↦ (a ⟶[V] b)) hx hz) := by
  subst hx hy hz; simp

end Transport

section DefinitionsAndClosure

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
variable {B : Type u₂} [EnrichedCategory V B] {A : Type u₃} [EnrichedCategory V A]

/-- A `V`-functor `G : EnrichedFunctor V B A` is *`V`-faithful* if each `G.map B₁ B₂` is a
monomorphism in `V`. -/
def IsFaithful (G : EnrichedFunctor V B A) : Prop := ∀ B₁ B₂ : B, Mono (G.map B₁ B₂)

/-- Definitional characterization of `G.IsFaithful V`. -/
@[grind =] lemma isFaithful_iff (G : EnrichedFunctor V B A) :
    G.IsFaithful V ↔ ∀ B₁ B₂ : B, Mono (G.map B₁ B₂) := Iff.rfl

/-- A `V`-functor `G : EnrichedFunctor V B A` is *`V`-fully-faithful* if each `G.map B₁ B₂` is an
isomorphism in `V`. -/
def IsFullyFaithful (G : EnrichedFunctor V B A) : Prop := ∀ B₁ B₂ : B, IsIso (G.map B₁ B₂)

/-- Definitional characterization of `G.IsFullyFaithful V`. -/
@[grind =] lemma isFullyFaithful_iff (G : EnrichedFunctor V B A) :
    G.IsFullyFaithful V ↔ ∀ B₁ B₂ : B, IsIso (G.map B₁ B₂) := Iff.rfl

/-- The identity `V`-functor `EnrichedFunctor.id V B` is `V`-fully-faithful. -/
lemma isFullyFaithful_id : (EnrichedFunctor.id V B).IsFullyFaithful V := by
  intro B₁ B₂; dsimp [EnrichedFunctor.id]; infer_instance

/-- The identity `V`-functor `EnrichedFunctor.id V B` is `V`-faithful. -/
lemma isFaithful_id : (EnrichedFunctor.id V B).IsFaithful V := by
  intro B₁ B₂; dsimp [EnrichedFunctor.id]; infer_instance

variable {V}

/-- Every `V`-fully-faithful `V`-functor is `V`-faithful. -/
lemma IsFullyFaithful.isFaithful {G : EnrichedFunctor V B A} (hG : G.IsFullyFaithful V) :
    G.IsFaithful V := by
  intro B₁ B₂; have : IsIso (G.map B₁ B₂) := hG B₁ B₂; infer_instance

/-- If `G` is `V`-faithful, its underlying ordinary functor `G.forget` is faithful. -/
lemma IsFaithful.faithful_forget {G : EnrichedFunctor V B A} (hG : G.IsFaithful V) :
    G.forget.Faithful where
  map_injective {X Y} f g hfg := by
    have hto := congrArg (ForgetEnrichment.homTo V) hfg
    simp only [EnrichedFunctor.forget_map, ForgetEnrichment.homTo_homOf] at hto
    have : Mono (G.map (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)) :=
      hG (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)
    rw [cancel_mono] at hto
    exact congrArg (ForgetEnrichment.homOf V) hto

variable {C : Type u₁} [EnrichedCategory V C]

/-- The composite `F.comp V G` of `V`-faithful `V`-functors is `V`-faithful. -/
lemma IsFaithful.comp {F : EnrichedFunctor V C B} {G : EnrichedFunctor V B A}
    (hF : F.IsFaithful V) (hG : G.IsFaithful V) : (F.comp V G).IsFaithful V := by
  intro C₁ C₂
  have : Mono (F.map C₁ C₂) := hF C₁ C₂
  have : Mono (G.map (F.obj C₁) (F.obj C₂)) := hG (F.obj C₁) (F.obj C₂)
  exact mono_comp (F.map C₁ C₂) (G.map (F.obj C₁) (F.obj C₂))

/-- If `F.comp V G` is `V`-faithful, then `F` is `V`-faithful. -/
lemma IsFaithful.of_comp {F : EnrichedFunctor V C B} {G : EnrichedFunctor V B A}
    (hFG : (F.comp V G).IsFaithful V) : F.IsFaithful V := by
  intro C₁ C₂
  have : Mono (F.map C₁ C₂ ≫ G.map (F.obj C₁) (F.obj C₂)) := hFG C₁ C₂
  exact mono_of_mono (F.map C₁ C₂) (G.map (F.obj C₁) (F.obj C₂))

/-- The composite `F.comp V G` of `V`-fully-faithful `V`-functors is `V`-fully-faithful. -/
lemma IsFullyFaithful.comp {F : EnrichedFunctor V C B} {G : EnrichedFunctor V B A}
    (hF : F.IsFullyFaithful V) (hG : G.IsFullyFaithful V) : (F.comp V G).IsFullyFaithful V := by
  intro C₁ C₂
  have : IsIso (F.map C₁ C₂) := hF C₁ C₂
  have : IsIso (G.map (F.obj C₁) (F.obj C₂)) := hG (F.obj C₁) (F.obj C₂)
  dsimp [EnrichedFunctor.comp]; infer_instance

/-- Over a braided monoidal base `V`, `G.op` is `V`-faithful whenever `G` is `V`-faithful. -/
lemma IsFaithful.op [BraidedCategory V] {G : EnrichedFunctor V B A} (hG : G.IsFaithful V) :
    G.op.IsFaithful V := fun B₁ B₂ ↦ hG B₂.unop B₁.unop

/-- Over a braided monoidal base `V`, `G.op` is `V`-faithful iff `G` is `V`-faithful. -/
@[grind =] lemma isFaithful_op_iff [BraidedCategory V] (G : EnrichedFunctor V B A) :
    G.op.IsFaithful V ↔ G.IsFaithful V :=
  ⟨fun h B₁ B₂ ↦ h (Opposite.op B₂) (Opposite.op B₁), IsFaithful.op⟩

/-- Over a braided monoidal base `V`, `G.op` is `V`-fully-faithful whenever `G` is. -/
lemma IsFullyFaithful.op [BraidedCategory V] {G : EnrichedFunctor V B A}
    (hG : G.IsFullyFaithful V) : G.op.IsFullyFaithful V := fun B₁ B₂ ↦ hG B₂.unop B₁.unop

/-- Over a braided monoidal base `V`, `G.op` is `V`-fully-faithful iff `G` is `V`-fully-faithful. -/
@[grind =] lemma isFullyFaithful_op_iff [BraidedCategory V] (G : EnrichedFunctor V B A) :
    G.op.IsFullyFaithful V ↔ G.IsFullyFaithful V :=
  ⟨fun h B₁ B₂ ↦ h (Opposite.op B₂) (Opposite.op B₁), IsFullyFaithful.op⟩

end DefinitionsAndClosure

section Factorization

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
variable {C : Type u₁} [EnrichedCategory V C] {B : Type u₂} [EnrichedCategory V B]
variable {A : Type u₃} [EnrichedCategory V A]

/-- Construct a `V`-functor `EnrichedFunctor V C B` factoring `Q : EnrichedFunctor V C A` through a
`V`-faithful `V`-functor `G : EnrichedFunctor V B A`. -/
def liftOfFaithful (Q : EnrichedFunctor V C A) (G : EnrichedFunctor V B A)
    (hG : G.IsFaithful V) (P_obj : C → B) (h_obj : ∀ c : C, G.obj (P_obj c) = Q.obj c)
    (P_map : ∀ c₁ c₂ : C, (c₁ ⟶[V] c₂) ⟶ (P_obj c₁ ⟶[V] P_obj c₂))
    (h_map : ∀ c₁ c₂ : C,
      P_map c₁ c₂ ≫ G.map (P_obj c₁) (P_obj c₂) ≫
        eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c₁) (h_obj c₂)) =
        Q.map c₁ c₂) : EnrichedFunctor V C B where
  obj := P_obj
  map := P_map
  map_id c := by
    have : Mono (G.map (P_obj c) (P_obj c)) := hG (P_obj c) (P_obj c)
    rw [← cancel_mono (G.map (P_obj c) (P_obj c)),
      ← cancel_mono (eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c) (h_obj c))),
      Category.assoc, Category.assoc, h_map c c, Q.map_id, G.map_id, eId_eqToHom (h_obj c)]
  map_comp c₁ c₂ c₃ := by
    have : Mono (G.map (P_obj c₁) (P_obj c₃)) := hG (P_obj c₁) (P_obj c₃)
    rw [← cancel_mono (G.map (P_obj c₁) (P_obj c₃)),
      ← cancel_mono (eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c₁) (h_obj c₃))),
      Category.assoc, Category.assoc, h_map c₁ c₃, Q.map_comp,
      ← h_map c₁ c₂, ← h_map c₂ c₃, ← tensorHom_comp_tensorHom_assoc,
      ← tensorHom_comp_tensorHom_assoc, eqToHom_tensor_eComp (h_obj c₁) (h_obj c₂) (h_obj c₃),
      ← reassoc_of% (G.map_comp (P_obj c₁) (P_obj c₂) (P_obj c₃))]
    simp only [Category.assoc]

/-- Object action of `liftOfFaithful` equals `P_obj`. -/
@[simp, grind =] lemma liftOfFaithful_obj {Q : EnrichedFunctor V C A} {G : EnrichedFunctor V B A}
    {hG : G.IsFaithful V} {P_obj : C → B} {h_obj : ∀ c : C, G.obj (P_obj c) = Q.obj c}
    {P_map : ∀ c₁ c₂ : C, (c₁ ⟶[V] c₂) ⟶ (P_obj c₁ ⟶[V] P_obj c₂)}
    {h_map : ∀ c₁ c₂ : C, P_map c₁ c₂ ≫ G.map (P_obj c₁) (P_obj c₂) ≫
      eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c₁) (h_obj c₂)) = Q.map c₁ c₂}
    (c : C) : (liftOfFaithful V Q G hG P_obj h_obj P_map h_map).obj c = P_obj c := rfl

/-- Hom-object action of `liftOfFaithful` equals `P_map`. -/
@[simp, grind =] lemma liftOfFaithful_map {Q : EnrichedFunctor V C A} {G : EnrichedFunctor V B A}
    {hG : G.IsFaithful V} {P_obj : C → B} {h_obj : ∀ c : C, G.obj (P_obj c) = Q.obj c}
    {P_map : ∀ c₁ c₂ : C, (c₁ ⟶[V] c₂) ⟶ (P_obj c₁ ⟶[V] P_obj c₂)}
    {h_map : ∀ c₁ c₂ : C, P_map c₁ c₂ ≫ G.map (P_obj c₁) (P_obj c₂) ≫
      eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c₁) (h_obj c₂)) = Q.map c₁ c₂}
    (c₁ c₂ : C) : (liftOfFaithful V Q G hG P_obj h_obj P_map h_map).map c₁ c₂ = P_map c₁ c₂ := rfl

/-- Composing `liftOfFaithful` with `G` recovers `Q`. -/
@[simp, grind =] lemma liftOfFaithful_comp (Q : EnrichedFunctor V C A) (G : EnrichedFunctor V B A)
    (hG : G.IsFaithful V) (P_obj : C → B) (h_obj : ∀ c : C, G.obj (P_obj c) = Q.obj c)
    (P_map : ∀ c₁ c₂ : C, (c₁ ⟶[V] c₂) ⟶ (P_obj c₁ ⟶[V] P_obj c₂))
    (h_map : ∀ c₁ c₂ : C, P_map c₁ c₂ ≫ G.map (P_obj c₁) (P_obj c₂) ≫
      eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c₁) (h_obj c₂)) = Q.map c₁ c₂) :
    (liftOfFaithful V Q G hG P_obj h_obj P_map h_map).comp V G = Q := by
  refine EnrichedFunctor.ext V (fun c ↦ h_obj c) fun c₁ c₂ ↦ ?_
  dsimp [EnrichedFunctor.comp]; rw [Category.assoc]; exact h_map c₁ c₂

/-- Any `V`-functor `P'` with object map `P_obj` satisfying `P'.comp V G = Q` equals
`liftOfFaithful`. -/
lemma eq_liftOfFaithful (Q : EnrichedFunctor V C A) (G : EnrichedFunctor V B A)
    (hG : G.IsFaithful V) (P_obj : C → B) (h_obj : ∀ c : C, G.obj (P_obj c) = Q.obj c)
    (P_map : ∀ c₁ c₂ : C, (c₁ ⟶[V] c₂) ⟶ (P_obj c₁ ⟶[V] P_obj c₂))
    (h_map : ∀ c₁ c₂ : C, P_map c₁ c₂ ≫ G.map (P_obj c₁) (P_obj c₂) ≫
      eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c₁) (h_obj c₂)) = Q.map c₁ c₂)
    {P' : EnrichedFunctor V C B} (h₁ : P'.obj = P_obj) (h₂ : P'.comp V G = Q) :
    P' = liftOfFaithful V Q G hG P_obj h_obj P_map h_map := by
  rcases P' with ⟨P'_obj, P'_map, h_id, h_comp⟩
  dsimp only at h₁; subst h₁; dsimp only [liftOfFaithful]; congr; ext c₁ c₂
  have : Mono (G.map (P'_obj c₁) (P'_obj c₂)) := hG (P'_obj c₁) (P'_obj c₂)
  have hEq : (G.obj (P'_obj c₁) ⟶[V] G.obj (P'_obj c₂)) = (Q.obj c₁ ⟶[V] Q.obj c₂) :=
    congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c₁) (h_obj c₂)
  have h2_map : P'_map c₁ c₂ ≫ G.map (P'_obj c₁) (P'_obj c₂) ≫ eqToHom hEq = Q.map c₁ c₂ := by
    subst h₂; revert hEq; dsimp [EnrichedFunctor.comp]; intro hEq; simp only [Category.comp_id]
  rw [← cancel_mono (G.map (P'_obj c₁) (P'_obj c₂)), ← cancel_mono (eqToHom hEq),
    Category.assoc, Category.assoc, h2_map, h_map c₁ c₂]

/-- Unique factorization of `Q : EnrichedFunctor V C A` through a `V`-faithful `V`-functor
`G : EnrichedFunctor V B A` along an object map `P_obj : C → B` when each `Q.map c₁ c₂` factors
through `G.map (P_obj c₁) (P_obj c₂)`. -/
theorem existsUnique_of_isFaithful (Q : EnrichedFunctor V C A) (G : EnrichedFunctor V B A)
    (hG : G.IsFaithful V) (P_obj : C → B) (h_obj : ∀ c : C, G.obj (P_obj c) = Q.obj c)
    (h_fac : ∀ c₁ c₂ : C, ∃ f : (c₁ ⟶[V] c₂) ⟶ (P_obj c₁ ⟶[V] P_obj c₂),
      f ≫ G.map (P_obj c₁) (P_obj c₂) ≫
        eqToHom (congrArg₂ (fun a₁ a₂ : A ↦ (a₁ ⟶[V] a₂)) (h_obj c₁) (h_obj c₂)) = Q.map c₁ c₂) :
    ∃! P : EnrichedFunctor V C B, P.obj = P_obj ∧ P.comp V G = Q := by
  classical
  choose P_map h_map using h_fac
  exact ⟨liftOfFaithful V Q G hG P_obj h_obj P_map h_map,
    ⟨rfl, liftOfFaithful_comp V Q G hG P_obj h_obj P_map h_map⟩,
    fun _ ⟨h₁, h₂⟩ ↦ eq_liftOfFaithful V Q G hG P_obj h_obj P_map h_map h₁ h₂⟩

end Factorization

end EnrichedFunctor

namespace Enriched

/-- The integer negation involution `z ↦ -z` as an isomorphism `(ℤ : Type 0) ≅ ℤ` in `Type 0`. -/
def intNegIso : (ℤ : Type 0) ≅ ℤ where
  hom := ↾fun z ↦ -z
  inv := ↾fun z ↦ -z
  hom_inv_id := by ext z; simp
  inv_hom_id := by ext z; simp

/-- Forward morphism of `intNegIso` is integer negation `z ↦ -z`. -/
@[simp, grind =] lemma intNegIso_hom : intNegIso.hom = ↾fun z : ℤ ↦ -z := rfl

/-- Inverse morphism of `intNegIso` is integer negation `z ↦ -z`. -/
@[simp, grind =] lemma intNegIso_inv : intNegIso.inv = ↾fun z : ℤ ↦ -z := rfl

/-- Automorphisms `X ≅ X` in `Type 0` equal to `intNegIso` on `ℤ` and `Iso.refl X` for `X ≠ ℤ`. -/
noncomputable def intNegConjIso (X : Type 0) : X ≅ X := by
  classical
  exact if h : X = ℤ then eqToIso h ≪≫ intNegIso ≪≫ eqToIso h.symm else Iso.refl X

/-- On `ℤ`, `intNegConjIso` evaluates to `intNegIso`. -/
@[simp, grind =] lemma intNegConjIso_int : intNegConjIso ℤ = intNegIso := by
  classical simp [intNegConjIso]

/-- For `X ≠ ℤ`, `intNegConjIso X` evaluates to `Iso.refl X`. -/
@[simp, grind =] lemma intNegConjIso_of_ne {X : Type 0} (h : X ≠ ℤ) :
    intNegConjIso X = Iso.refl X := by classical simp [intNegConjIso, h]

/-- Auto-equivalence `Type 0 ⥤ Type 0` fixing objects and conjugating maps by `intNegConjIso`. -/
noncomputable def intNegConjFunctor : Type 0 ⥤ Type 0 where
  obj X := X
  map {X Y} f := (intNegConjIso X).inv ≫ f ≫ (intNegConjIso Y).hom

/-- `intNegConjFunctor` acts as the identity on objects. -/
@[simp, grind =] lemma intNegConjFunctor_obj (X : Type 0) : intNegConjFunctor.obj X = X := rfl

/-- `intNegConjFunctor` conjugates each morphism by `intNegConjIso`. -/
@[simp, grind =] lemma intNegConjFunctor_map {X Y : Type 0} (f : X ⟶ Y) :
    intNegConjFunctor.map f = (intNegConjIso X).inv ≫ f ≫ (intNegConjIso Y).hom := rfl

/-- `intNegConjFunctor` is distinct from `𝟭 (Type 0)` since it maps `z ↦ 1` on `ℤ` to `z ↦ -1`. -/
lemma intNegConjFunctor_ne_id : intNegConjFunctor ≠ 𝟭 (Type 0) := by
  intro h
  have hm := Functor.congr_hom h (↾(fun _ : ℤ ↦ (1 : ℤ)) : (ℤ : Type 0) ⟶ ℤ)
  simp only [intNegConjFunctor_obj, Functor.id_obj, intNegConjFunctor_map, Functor.id_map,
    intNegConjIso_int] at hm
  have heval := ConcreteCategory.congr_hom hm (0 : ℤ)
  simp at heval

/-- Conjugation by `intNegConjIso` makes `intNegConjFunctor` faithful. -/
scoped instance faithful_intNegConjFunctor : intNegConjFunctor.Faithful where
  map_injective hfg := by
    simpa [intNegConjFunctor_map] using (intNegConjIso _).hom ≫= hfg =≫ (intNegConjIso _).inv

/-- The monoidal unit of `Type 0` is `intNegConjFunctor`-discrete. -/
lemma isUDiscreteUnit_intNegConjFunctor : IsUDiscreteUnit (Type 0) intNegConjFunctor :=
  fun X ↦ ((intNegConjIso (𝟙_ (Type 0))).homCongr (intNegConjIso X)).bijective

/-- `(Type 0, intNegConjFunctor)` is a construct with function spaces distinct from `𝟭 (Type 0)`. -/
lemma isFunctionSpaceConstruct_intNegConjFunctor :
    IsFunctionSpaceConstruct (Type 0) intNegConjFunctor :=
  ⟨inferInstance, isFunctionSpaceConstruct_id_type.subsingleton_unit,
    isFunctionSpaceConstruct_id_type.nonempty_unit, isUDiscreteUnit_intNegConjFunctor⟩

/-- Non-vacuity of `IsFunctionSpaceConstruct` on `Type 0`. -/
lemma exists_isFunctionSpaceConstruct_type :
    ∃ U : Type 0 ⥤ Type 0, U ≠ 𝟭 (Type 0) ∧ IsFunctionSpaceConstruct (Type 0) U :=
  ⟨intNegConjFunctor, intNegConjFunctor_ne_id, isFunctionSpaceConstruct_intNegConjFunctor⟩

/-- Non-vacuity of `IsUDiscreteUnit` on `Type 0`. -/
lemma exists_isUDiscreteUnit_type :
    ∃ U : Type 0 ⥤ Type 0, U ≠ 𝟭 (Type 0) ∧ IsUDiscreteUnit (Type 0) U :=
  ⟨intNegConjFunctor, intNegConjFunctor_ne_id, isUDiscreteUnit_intNegConjFunctor⟩

/-- `(Type 0)ᵒᵖ` is not well-pointed: morphisms out of `𝟙_ (Type 0)ᵒᵖ` correspond to maps into the
terminal singleton `𝟙_ (Type 0)` and cannot separate `𝟙 (op ℤ)` from `intNegIso.hom.op`. -/
lemma not_isWellPointed_typeOp : ¬ IsWellPointed (Type 0)ᵒᵖ := by
  intro hWP
  have h_eq : (𝟙 (op (ℤ : Type 0)) : op (ℤ : Type 0) ⟶ op ℤ) = intNegIso.hom.op :=
    hWP.hom_ext fun _ ↦ Quiver.Hom.unop_inj (CartesianMonoidalCategory.toUnit_unique _ _)
  have heval := ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h_eq) (1 : ℤ)
  simp at heval

/-- The constant functor `Type 0 ⥤ Type 0` sending every type to `ℤ` and every map to `𝟙 ℤ`. -/
def constIntFunctor : Type 0 ⥤ Type 0 := (Functor.const (Type 0)).obj ℤ

/-- `constIntFunctor` sends every object to `ℤ`. -/
@[simp, grind =] lemma constIntFunctor_obj (X : Type 0) : constIntFunctor.obj X = ℤ := rfl

/-- `constIntFunctor` sends every morphism to `𝟙 ℤ`. -/
@[simp, grind =] lemma constIntFunctor_map {X Y : Type 0} (f : X ⟶ Y) :
    constIntFunctor.map f = 𝟙 ℤ := rfl

/-- The constant `ℤ`-valued functor on `Type 0` fails `IsUDiscreteUnit`. -/
lemma not_isUDiscreteUnit_constIntFunctor : ¬ IsUDiscreteUnit (Type 0) constIntFunctor := by
  intro hU
  let f₀ : 𝟙_ (Type 0) ⟶ (ℤ : Type 0) := ↾fun _ ↦ 0
  let f₁ : 𝟙_ (Type 0) ⟶ (ℤ : Type 0) := ↾fun _ ↦ 1
  have hf : f₀ = f₁ := (hU ℤ).1 (by simp [constIntFunctor_map])
  have heval := ConcreteCategory.congr_hom hf (CartesianMonoidalCategory.toUnit ℤ 0)
  simp [f₀, f₁] at heval

/-- Non-tautology of `IsUDiscreteUnit` on `Type 0`. -/
lemma exists_not_isUDiscreteUnit_type : ∃ U : Type 0 ⥤ Type 0, ¬ IsUDiscreteUnit (Type 0) U :=
  ⟨constIntFunctor, not_isUDiscreteUnit_constIntFunctor⟩

/-- The constant `ℤ`-valued functor on `Type 0` fails `IsFunctionSpaceConstruct`. -/
lemma not_isFunctionSpaceConstruct_constIntFunctor :
    ¬ IsFunctionSpaceConstruct (Type 0) constIntFunctor :=
  fun h ↦ not_isUDiscreteUnit_constIntFunctor h.isUDiscreteUnit

/-- Non-tautology of `IsFunctionSpaceConstruct` on `Type 0`. -/
lemma exists_not_isFunctionSpaceConstruct_type :
    ∃ U : Type 0 ⥤ Type 0, ¬ IsFunctionSpaceConstruct (Type 0) U :=
  ⟨constIntFunctor, not_isFunctionSpaceConstruct_constIntFunctor⟩

private lemma eHomEquiv_conj_intNegConjIso {X Y : Type 0} (f : X ⟶ Y) :
    eHomEquiv (Type 0) ((intNegConjIso X).inv ≫ f ≫ (intNegConjIso Y).hom) =
      eHomEquiv (Type 0) f ≫ eHomWhiskerRight (Type 0) (intNegConjIso X).inv Y ≫
        eHomWhiskerLeft (Type 0) X (intNegConjIso Y).hom := by
  rw [eHomEquiv_comp_eHomWhiskerRight_assoc, eHomEquiv_comp_eHomWhiskerLeft, Category.assoc]

/-- Non-identity `(Type 0)`-enriched auto-equivalence fixing every object and conjugating
hom-objects by `intNegConjIso`. -/
noncomputable def intNegConjEnrichedFunctor : EnrichedFunctor (Type 0) (Type 0) (Type 0) where
  obj X := X
  map X Y := eHomWhiskerRight (Type 0) (intNegConjIso X).inv Y ≫
    eHomWhiskerLeft (Type 0) X (intNegConjIso Y).hom
  map_id X := by
    rw [← eHomEquiv_id, ← eHomEquiv_conj_intNegConjIso, Category.id_comp, Iso.inv_hom_id]
  map_comp X Y Z := by
    refine isWellPointed_type.hom_ext fun u ↦ ?_
    obtain ⟨f, g, rfl⟩ : ∃ (f : X ⟶ Y) (g : Y ⟶ Z),
        u = (λ_ (𝟙_ (Type 0))).inv ≫ (eHomEquiv (Type 0) f ⊗ₘ eHomEquiv (Type 0) g) := by
      refine ⟨(eHomEquiv (Type 0)).symm (u ≫ CartesianMonoidalCategory.fst _ _),
        (eHomEquiv (Type 0)).symm (u ≫ CartesianMonoidalCategory.snd _ _), ?_⟩
      apply CartesianMonoidalCategory.hom_ext <;> (ext p; rfl)
    calc
      ((λ_ (𝟙_ (Type 0))).inv ≫ (eHomEquiv (Type 0) f ⊗ₘ eHomEquiv (Type 0) g)) ≫
          eComp (Type 0) X Y Z ≫ eHomWhiskerRight (Type 0) (intNegConjIso X).inv Z ≫
            eHomWhiskerLeft (Type 0) X (intNegConjIso Z).hom
        = eHomEquiv (Type 0) (((intNegConjIso X).inv ≫ f ≫ (intNegConjIso Y).hom) ≫
            ((intNegConjIso Y).inv ≫ g ≫ (intNegConjIso Z).hom)) := by
            rw [Category.assoc, ← eHomEquiv_comp_assoc, ← eHomEquiv_conj_intNegConjIso]; simp
      _ = ((λ_ (𝟙_ (Type 0))).inv ≫ (eHomEquiv (Type 0) f ⊗ₘ eHomEquiv (Type 0) g)) ≫
            ((eHomWhiskerRight (Type 0) (intNegConjIso X).inv Y ≫
                eHomWhiskerLeft (Type 0) X (intNegConjIso Y).hom) ⊗ₘ
              (eHomWhiskerRight (Type 0) (intNegConjIso Y).inv Z ≫
                eHomWhiskerLeft (Type 0) Y (intNegConjIso Z).hom)) ≫
              eComp (Type 0) X Y Z := by
            rw [eHomEquiv_comp, eHomEquiv_conj_intNegConjIso f, eHomEquiv_conj_intNegConjIso g,
              ← tensorHom_comp_tensorHom_assoc, Category.assoc]

/-- `intNegConjEnrichedFunctor` acts as the identity on objects. -/
@[simp, grind =] lemma intNegConjEnrichedFunctor_obj (X : Type 0) :
    intNegConjEnrichedFunctor.obj X = X := rfl

/-- `intNegConjEnrichedFunctor` acts on hom-objects by whiskered conjugation via
`intNegConjIso`. -/
@[simp, grind =] lemma intNegConjEnrichedFunctor_map (X Y : Type 0) :
    intNegConjEnrichedFunctor.map X Y =
      eHomWhiskerRight (Type 0) (intNegConjIso X).inv Y ≫
        eHomWhiskerLeft (Type 0) X (intNegConjIso Y).hom := rfl

/-- `intNegConjEnrichedFunctor` is distinct from `EnrichedFunctor.id (Type 0) (Type 0)`. -/
lemma intNegConjEnrichedFunctor_ne_id :
    intNegConjEnrichedFunctor ≠ EnrichedFunctor.id (Type 0) (Type 0) := by
  intro h
  have hm := EnrichedFunctor.congr_map h (ℤ : Type 0) (ℤ : Type 0)
  simp only [intNegConjEnrichedFunctor_map, EnrichedFunctor.id_map, intNegConjIso_int] at hm
  have hglobal := eHomEquiv (Type 0) (↾(fun _ : ℤ ↦ (1 : ℤ)) : (ℤ : Type 0) ⟶ ℤ) ≫= hm
  rw [eHomEquiv_comp_eHomWhiskerRight_assoc, eHomEquiv_comp_eHomWhiskerLeft] at hglobal
  have heval := ConcreteCategory.congr_hom ((eHomEquiv (Type 0)).injective hglobal) (0 : ℤ)
  simp at heval

/-- `intNegConjEnrichedFunctor` is `(Type 0)`-fully-faithful. -/
lemma isFullyFaithful_intNegConjEnrichedFunctor :
    intNegConjEnrichedFunctor.IsFullyFaithful (Type 0) :=
  fun X Y ↦ (((eYoneda (Type 0) Y).mapIso (intNegConjIso X).symm.op).trans
    ((eCoyoneda (Type 0) X).mapIso (intNegConjIso Y))).isIso_hom

/-- Non-vacuity of `EnrichedFunctor.IsFullyFaithful` on `Type 0`. -/
lemma exists_isFullyFaithful_type :
    ∃ G : EnrichedFunctor (Type 0) (Type 0) (Type 0),
      G ≠ EnrichedFunctor.id (Type 0) (Type 0) ∧ G.IsFullyFaithful (Type 0) :=
  ⟨intNegConjEnrichedFunctor, intNegConjEnrichedFunctor_ne_id,
    isFullyFaithful_intNegConjEnrichedFunctor⟩

/-- For every nonempty `A : Type u`, `enrichedCoyoneda (Type u) A` is `(Type u)`-faithful. -/
lemma isFaithful_enrichedCoyoneda_type.{u} (A : Type u) [Nonempty A] :
    (enrichedCoyoneda (Type u) A).IsFaithful (Type u) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  intro B₁ B₂; rw [mono_iff_injective]; intro f₁ f₂ hf
  apply TypeCat.Hom.ext; ext b
  exact congrArg (fun (k : (A ⟶ B₁) ⟶ (A ⟶ B₂)) ↦ (k (↾fun _ : A ↦ b) : A ⟶ B₂) a₀) hf

/-- `enrichedCoyoneda (Type 0) ℤ` is distinct from `EnrichedFunctor.id (Type 0) (Type 0)`. -/
lemma enrichedCoyoneda_int_ne_id :
    enrichedCoyoneda (Type 0) (ℤ : Type 0) ≠ EnrichedFunctor.id (Type 0) (Type 0) := by
  intro h
  have hobj : EnrichedCategory.Hom (V := Type 0) ℤ (Fin 3) = Fin 3 :=
    EnrichedFunctor.congr_obj h (Fin 3)
  have : Finite (EnrichedCategory.Hom (V := Type 0) ℤ (Fin 3)) :=
    hobj.symm ▸ (inferInstance : Finite (Fin 3))
  let pt : 𝟙_ (Type 0) := CartesianMonoidalCategory.toUnit ℤ 0
  let ι : ℤ → EnrichedCategory.Hom (V := Type 0) ℤ (Fin 3) := fun n ↦
    eHomEquiv (Type 0) (↾fun z : ℤ ↦ if z = n then (1 : Fin 3) else 0) pt
  have hι : Function.Injective ι := by
    intro m n hmn
    have heq_hom : eHomEquiv (Type 0) (↾fun z : ℤ ↦ if z = m then (1 : Fin 3) else 0) =
        eHomEquiv (Type 0) (↾fun z : ℤ ↦ if z = n then (1 : Fin 3) else 0) := by
      ext u
      have hu : u = pt := ConcreteCategory.congr_hom
        (CartesianMonoidalCategory.toUnit_unique (↾fun _ : ℤ ↦ u)
          (CartesianMonoidalCategory.toUnit ℤ)) 0
      exact hu ▸ hmn
    have hfn := ConcreteCategory.congr_hom ((eHomEquiv (Type 0)).injective heq_hom) m
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, ↓reduceIte] at hfn
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h' ↦ (hne h').elim] at hfn
    exact absurd hfn (by decide)
  have : Finite ℤ := Finite.of_injective ι hι
  exact not_finite ℤ

/-- `enrichedCoyoneda (Type 0) ℤ` is `(Type 0)`-faithful. -/
lemma isFaithful_enrichedCoyoneda_int :
    (enrichedCoyoneda (Type 0) (ℤ : Type 0)).IsFaithful (Type 0) :=
  isFaithful_enrichedCoyoneda_type ℤ

/-- `enrichedCoyoneda (Type 0) ℤ` is not `(Type 0)`-fully-faithful, separating `IsFaithful` from
`IsFullyFaithful`. -/
lemma not_isFullyFaithful_enrichedCoyoneda_int :
    ¬ (enrichedCoyoneda (Type 0) (ℤ : Type 0)).IsFullyFaithful (Type 0) := by
  intro hFF
  have hsurj : Function.Surjective ((enrichedCoyoneda (Type 0) (ℤ : Type 0)).map ℤ ℤ) := by
    have : IsIso ((enrichedCoyoneda (Type 0) (ℤ : Type 0)).map ℤ ℤ) := hFF ℤ ℤ
    exact (asIso ((enrichedCoyoneda (Type 0) (ℤ : Type 0)).map ℤ ℤ)).toEquiv.surjective
  let δ : ((ℤ : Type 0) ⟶ ℤ) ⟶ ((ℤ : Type 0) ⟶ ℤ) := ↾fun f ↦ ↾fun _ ↦ f 1 - f 0
  let ev : (((ℤ : Type 0) ⟶ ℤ) ⟶ ((ℤ : Type 0) ⟶ ℤ)) → ((ℤ : Type 0) ⟶ ℤ) → ℤ :=
    fun k f ↦ (k f : (ℤ : Type 0) ⟶ ℤ) 0
  obtain ⟨g, hg⟩ := hsurj δ
  have hg_id := congrArg (fun k ↦ ev k (𝟙 (ℤ : Type 0))) hg
  have hg_zero := congrArg (fun k ↦ ev k (↾fun _ : ℤ ↦ (0 : ℤ))) hg
  have hlhs : ev (((enrichedCoyoneda (Type 0) (ℤ : Type 0)).map ℤ ℤ) g) (𝟙 (ℤ : Type 0)) =
      ev (((enrichedCoyoneda (Type 0) (ℤ : Type 0)).map ℤ ℤ) g) (↾fun _ : ℤ ↦ (0 : ℤ)) := rfl
  have hrhs1 : ev δ (𝟙 (ℤ : Type 0)) = 1 := rfl
  have hrhs0 : ev δ (↾fun _ : ℤ ↦ (0 : ℤ)) = 0 := rfl
  omega

/-- Non-vacuity of `EnrichedFunctor.IsFaithful` on `Type 0`. -/
lemma exists_isFaithful_type :
    ∃ G : EnrichedFunctor (Type 0) (Type 0) (Type 0),
      G ≠ EnrichedFunctor.id (Type 0) (Type 0) ∧ G.IsFaithful (Type 0) :=
  ⟨enrichedCoyoneda (Type 0) (ℤ : Type 0), enrichedCoyoneda_int_ne_id,
    isFaithful_enrichedCoyoneda_int⟩

/-- The constant `(Type 0)`-functor sending every type to `ℤ` and every hom-object to `𝟙 ℤ`. -/
def constIntEnrichedFunctor : EnrichedFunctor (Type 0) (Type 0) (Type 0) where
  obj _ := ℤ
  map _ _ := ↾fun _ ↦ ↾fun z ↦ z
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `constIntEnrichedFunctor` sends every object to `ℤ`. -/
@[simp, grind =] lemma constIntEnrichedFunctor_obj (X : Type 0) :
    constIntEnrichedFunctor.obj X = ℤ := rfl

/-- `constIntEnrichedFunctor` sends every hom-object to the constant identity function on `ℤ`. -/
@[simp, grind =] lemma constIntEnrichedFunctor_map (X Y : Type 0) :
    constIntEnrichedFunctor.map X Y = ↾fun _ ↦ ↾fun z ↦ z := rfl

/-- `constIntEnrichedFunctor` is not `(Type 0)`-faithful. -/
lemma not_isFaithful_constIntEnrichedFunctor :
    ¬ constIntEnrichedFunctor.IsFaithful (Type 0) := by
  intro hG
  have : Mono (constIntEnrichedFunctor.map ℤ ℤ) := hG ℤ ℤ
  have h_eq : (↾fun (_ : ℤ) ↦
      (↾fun (_ : ℤ) ↦ (0 : ℤ) : EnrichedCategory.Hom (V := Type 0) ℤ ℤ) :
      (ℤ : Type 0) ⟶ EnrichedCategory.Hom (V := Type 0) ℤ ℤ) =
      (↾fun (_ : ℤ) ↦
        (↾fun (_ : ℤ) ↦ (1 : ℤ) : EnrichedCategory.Hom (V := Type 0) ℤ ℤ) :
        (ℤ : Type 0) ⟶ EnrichedCategory.Hom (V := Type 0) ℤ ℤ) :=
    (cancel_mono (constIntEnrichedFunctor.map ℤ ℤ)).mp rfl
  have h1 : (↾fun (_ : ℤ) ↦ (0 : ℤ)) = (↾fun (_ : ℤ) ↦ (1 : ℤ)) :=
    ConcreteCategory.congr_hom h_eq 0
  have heval := ConcreteCategory.congr_hom h1 0
  simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at heval
  omega

/-- Non-tautology of `EnrichedFunctor.IsFaithful` on `Type 0`. -/
lemma exists_not_isFaithful_type :
    ∃ G : EnrichedFunctor (Type 0) (Type 0) (Type 0), ¬ G.IsFaithful (Type 0) :=
  ⟨constIntEnrichedFunctor, not_isFaithful_constIntEnrichedFunctor⟩

/-- `constIntEnrichedFunctor` is not `(Type 0)`-fully-faithful. -/
lemma not_isFullyFaithful_constIntEnrichedFunctor :
    ¬ constIntEnrichedFunctor.IsFullyFaithful (Type 0) :=
  fun hFF ↦ not_isFaithful_constIntEnrichedFunctor hFF.isFaithful

/-- Non-tautology of `EnrichedFunctor.IsFullyFaithful` on `Type 0`. -/
lemma exists_not_isFullyFaithful_type :
    ∃ G : EnrichedFunctor (Type 0) (Type 0) (Type 0), ¬ G.IsFullyFaithful (Type 0) :=
  ⟨constIntEnrichedFunctor, not_isFullyFaithful_constIntEnrichedFunctor⟩

end Enriched

end CategoryTheory
