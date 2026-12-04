module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic
public import TauCeti.AlgebraicGeometry.Stack.Basic

import Mathlib.CategoryTheory.Groupoid.Discrete
import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical

/-!
# Discrete Pseudofunctors, Sheaves of Sets, and Representable Scheme Stacks

Every contravariant set-valued presheaf `P : Cᵒᵖ ⥤ Type w` embeds into the `2`-category of
category-valued pseudofunctors `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w}` by viewing each section set
`P(S)` as the discrete category `Discrete (P.obj (op S))` whose only morphisms are identities.
Over the big category `Scheme.{u}` of schemes, composing with canonical object-universe lifting
lands in `TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}` (`LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ
Cat.{u, u + 1}`), placing representable functors of points `Hom_Sch(-, X)` in the exact ambient
carrier of scheme prestacks and stacks.

This module formalizes the discrete pseudofunctor construction on general sites and on `Scheme.{u}`,
proves the complete two-way dictionary equating the prestack condition
(`Pseudofunctor.IsPrestackFor` and `Pseudofunctor.IsPrestack`) with presheaf separatedness
(`Presieve.IsSeparatedFor` and `Presieve.IsSeparated`) and the stack condition
(`Pseudofunctor.IsStackFor` and `Pseudofunctor.IsStack`) with the sheaf condition
(`Presieve.IsSheafFor`, `Presieve.IsSheaf`, and `Presheaf.IsSheaf`), deduces that every
representable scheme pseudofunctor is a stack in groupoids for every subcanonical topology on
`Scheme.{u}` (including the fpqc, pro-étale, fppf, étale, Nisnevich, and Zariski topologies), and
exhibits explicit `[Nontrivial]` separation witnesses on the two-point discrete space `Bool`.

## Main declarations

* `PaperLib.CategoryTheory.Presheaf.discretePseudofunctor`: the discrete `Cat.{w, w}`-valued
  pseudofunctor associated to a presheaf `P : Cᵒᵖ ⥤ Type w`, with strong functoriality
  `PaperLib.CategoryTheory.Presheaf.discretePseudofunctorMap`.
* `PaperLib.CategoryTheory.Pseudofunctor.instIsDiscreteDescentData`: discrete-category instance
  on `F.DescentData f` whenever all fiber categories of `F` are discrete, together with the
  canonical bijection `PaperLib.CategoryTheory.Presheaf.discretePseudofunctorDescentDataEquiv`
  onto compatible families `Subtype (Presieve.Arrows.Compatible P f)`.
* `PaperLib.CategoryTheory.Presheaf.isPrestackFor_discretePseudofunctor_iff`,
  `PaperLib.CategoryTheory.Presheaf.isStackFor_discretePseudofunctor_iff`,
  `PaperLib.CategoryTheory.Presheaf.isPrestack_discretePseudofunctor_iff`,
  `PaperLib.CategoryTheory.Presheaf.isStack_discretePseudofunctor_iff`,
  `PaperLib.CategoryTheory.Presheaf.isStack_discretePseudofunctor_iff_isSheaf`: the
  presieve-level and site-level prestack–separated and stack–sheaf equivalences for
  `discretePseudofunctor P`.
* `PaperLib.CategoryTheory.uliftCatFunctor`: universe-lifting functor
  `Cat.{v, u} ⥤ Cat.{v, max u w}` via `ULift`.
* `PaperLib.AlgebraicGeometry.presheafSchPseudofunctor`,
  `PaperLib.AlgebraicGeometry.presheafSchPseudofunctorMap`,
  `PaperLib.AlgebraicGeometry.schemeSchPseudofunctor`,
  `PaperLib.AlgebraicGeometry.schemeSchPseudofunctorMap`: universe-lifted discrete scheme
  pseudofunctors and representable scheme stacks in `SchPseudofunctor.{u}`, together with their
  fiber equivalences and complete prestack/stack dictionary.
* `PaperLib.AlgebraicGeometry.instIsStackSchemeSchPseudofunctor`,
  `PaperLib.AlgebraicGeometry.isStack_schemeSchPseudofunctor_fpqcTopology`,
  `PaperLib.AlgebraicGeometry.isStack_schemeSchPseudofunctor_fppfTopology`,
  `PaperLib.AlgebraicGeometry.isStack_schemeSchPseudofunctor_etaleTopology`,
  `PaperLib.AlgebraicGeometry.isStack_schemeSchPseudofunctor_zariskiTopology`: subcanonical and
  big scheme-site stack theorems for representable scheme pseudofunctors.
* `PaperLib.TopologicalSpace.Opens.boolConstPresheaf`,
  `PaperLib.TopologicalSpace.Opens.not_isPrestack_discretePseudofunctor_boolConstPresheaf`,
  `PaperLib.TopologicalSpace.Opens.boolConstFuncPresheaf`,
  `PaperLib.TopologicalSpace.Opens.isPrestack_discretePseudofunctor_boolConstFuncPresheaf`,
  `PaperLib.TopologicalSpace.Opens.not_isStack_discretePseudofunctor_boolConstFuncPresheaf`:
  `[Nontrivial]` open-set site witnesses separating arbitrary discrete pseudofunctors, prestacks,
  and stacks.

## References

* M. Olsson, *Algebraic Spaces and Stacks*, American Mathematical Society, Providence, RI, 2016,
  doi:10.1090/coll/062.
* G. Laumon and L. Moret-Bailly, *Champs algébriques*, Springer-Verlag, Berlin, 2000,
  ISBN 9783540657613, doi:10.1007/978-3-540-24899-6.
* B. Fantechi, L. Göttsche, L. Illusie, S. Kleiman, N. Nitsure, and A. Vistoli,
  *Fundamental Algebraic Geometry*, American Mathematical Society, Providence, RI, 2006,
  doi:10.1090/surv/123.
* A. Grothendieck, *Éléments de géométrie algébrique : I. Le langage des schémas*,
  Publ. Math. IHÉS **4** (1960), 5–228, doi:10.1007/bf02684778.
* S. Mac Lane, *Categories for the Working Mathematician*, Springer, New York, 1971,
  doi:10.1007/978-1-4612-9839-7.
-/

public section

open CategoryTheory Opposite Bicategory

universe t w v' u' v u

/-! ### 1. General Discrete Descent Data and Discrete Pseudofunctors on Sites -/

namespace PaperLib.CategoryTheory.Pseudofunctor

section DiscreteDescent

variable {C : Type u} [Category.{v} C]

/-- Whenever every fiber category `F.obj X` of a contravariant `Cat`-valued pseudofunctor `F` is
discrete, the descent category `F.DescentData f` along any family of morphisms `f : ∀ i, X i ⟶ S`
is also a discrete category. -/
scoped instance instIsDiscreteDescentData {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    [∀ X, IsDiscrete (F.obj X)] {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    IsDiscrete (F.DescentData f) where
  subsingleton M₁ M₂ := ⟨fun (φ ψ : M₁ ⟶ M₂) ↦ by
    ext i
    exact Subsingleton.elim (φ.hom i) (ψ.hom i)⟩
  eq_of_hom {D₁ D₂} φ := by
    cases D₁ with | mk obj₁ hom₁ pull₁ self₁ comp₁ =>
    cases D₂ with | mk obj₂ hom₂ pull₂ self₂ comp₂ =>
    have hobj : obj₁ = obj₂ := funext fun i ↦ IsDiscrete.eq_of_hom (φ.hom i)
    subst hobj
    congr
    funext Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    exact Subsingleton.elim (hom₁ q f₁ f₂ hf₁ hf₂) (hom₂ q f₁ f₂ hf₁ hf₂)

/-- Canonical bijection between objects of `F.DescentData f` and compatible families of sections
`Subtype (Presieve.Arrows.Compatible P f)` whenever `F` has discrete fibers equipped with natural
object bijections `e X : F.obj (.mk (op X)) ≃ P.obj (op X)`. -/
@[expose]
def descentDataEquivCompatibleOfEquiv {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    [∀ X, IsDiscrete (F.obj X)] (P : Cᵒᵖ ⥤ Type w)
    (e : ∀ X : C, F.obj (.mk (op X)) ≃ P.obj (op X))
    (he : ∀ {X Y : C} (g : X ⟶ Y) (m : F.obj (.mk (op Y))),
      e X ((F.map g.op.toLoc).toFunctor.obj m) = P.map g.op (e Y m))
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    F.DescentData f ≃ Subtype (Presieve.Arrows.Compatible P f) where
  toFun D :=
    { val := fun i ↦ e (X i) (D.obj i)
      property := fun i₁ i₂ Y g₁ g₂ hg ↦ by
        rw [← he g₁ (D.obj i₁), ← he g₂ (D.obj i₂)]
        exact congrArg (e Y) (IsDiscrete.eq_of_hom (D.hom (g₁ ≫ f i₁) g₁ g₂ rfl hg.symm)) }
  invFun s :=
    { obj := fun i ↦ (e (X i)).symm (s.val i)
      hom := fun Y _ i₁ i₂ g₁ g₂ hg₁ hg₂ ↦
        eqToHom ((e Y).injective (by
          rw [he g₁, he g₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact s.property i₁ i₂ Y g₁ g₂ (hg₁.trans hg₂.symm)))
      pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _
      hom_self := fun _ _ _ _ _ ↦ Subsingleton.elim _ _
      hom_comp := fun _ _ _ _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _ }
  left_inv D :=
    IsDiscrete.eq_of_hom (C := F.DescentData f)
      ({ hom := fun i ↦ eqToHom ((e (X i)).symm_apply_apply (D.obj i))
         comm := fun _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _ } : _ ⟶ D)
  right_inv s := by
    ext i
    exact (e (X i)).apply_symm_apply (s.val i)

private lemma isPrestackFor_ofArrows_iff_isSeparatedFor_of_equiv
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} [∀ X, IsDiscrete (F.obj X)] (P : Cᵒᵖ ⥤ Type w)
    (e : ∀ X : C, F.obj (.mk (op X)) ≃ P.obj (op X))
    (he : ∀ {X Y : C} (g : X ⟶ Y) (m : F.obj (.mk (op Y))),
      e X ((F.map g.op.toLoc).toFunctor.obj m) = P.map g.op (e Y m))
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    F.IsPrestackFor (Presieve.ofArrows X f) ↔
      Presieve.IsSeparatedFor P (Presieve.ofArrows X f) := by
  let E := descentDataEquivCompatibleOfEquiv P e he f
  have hE : ∀ m : F.obj (.mk (op S)),
      E ((F.toDescentData f).obj m) = Presieve.Arrows.toCompatible P f (e S m) := fun m ↦ by
    ext i
    exact he (f i) m
  rw [Pseudofunctor.isPrestackFor_ofArrows_iff, Functor.FullyFaithful.nonempty_iff_map_bijective]
  refine ⟨fun h x t₁ t₂ ht₁ ht₂ ↦ ?_, fun h M N ↦ ?_⟩
  · let M₁ := (e S).symm t₁
    let M₂ := (e S).symm t₂
    have hD : (F.toDescentData f).obj M₁ = (F.toDescentData f).obj M₂ := E.injective (by
      rw [hE, hE]
      ext i
      dsimp [Presieve.Arrows.toCompatible, M₁, M₂]
      rw [(e S).apply_symm_apply, (e S).apply_symm_apply,
        ht₁ (f i) (Presieve.ofArrows.mk i), ht₂ (f i) (Presieve.ofArrows.mk i)])
    obtain ⟨φ, -⟩ := (h M₁ M₂).surjective (eqToHom hD)
    simpa [M₁, M₂] using congrArg (e S) (IsDiscrete.eq_of_hom φ)
  · refine ⟨fun φ ψ _ ↦ Subsingleton.elim φ ψ, fun ψ ↦ ?_⟩
    have hcompat := congrArg E (IsDiscrete.eq_of_hom ψ)
    rw [hE, hE] at hcompat
    have heq : e S M = e S N := h.ext fun Y g hg ↦ by
      rcases hg with ⟨i⟩
      exact congr_fun (congrArg Subtype.val hcompat) i
    exact ⟨eqToHom ((e S).injective heq), Subsingleton.elim _ _⟩

private lemma isStackFor_ofArrows_iff_isSheafFor_of_equiv
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} [∀ X, IsDiscrete (F.obj X)] (P : Cᵒᵖ ⥤ Type w)
    (e : ∀ X : C, F.obj (.mk (op X)) ≃ P.obj (op X))
    (he : ∀ {X Y : C} (g : X ⟶ Y) (m : F.obj (.mk (op Y))),
      e X ((F.map g.op.toLoc).toFunctor.obj m) = P.map g.op (e Y m))
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    F.IsStackFor (Presieve.ofArrows X f) ↔
      Presieve.IsSheafFor P (Presieve.ofArrows X f) := by
  let E := descentDataEquivCompatibleOfEquiv P e he f
  have hE : ∀ m : F.obj (.mk (op S)),
      E ((F.toDescentData f).obj m) = Presieve.Arrows.toCompatible P f (e S m) := fun m ↦ by
    ext i
    exact he (f i) m
  rw [Pseudofunctor.isStackFor_ofArrows_iff,
    Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨fun t₁ t₂ ht ↦ ?_, fun s ↦ ?_⟩
    · let M₁ := (e S).symm t₁
      let M₂ := (e S).symm t₂
      have hD : (F.toDescentData f).obj M₁ = (F.toDescentData f).obj M₂ := E.injective (by
        rw [hE, hE]
        simpa [M₁, M₂] using ht)
      have hM : M₁ = M₂ := IsDiscrete.eq_of_hom ((F.toDescentData f).preimage (eqToHom hD))
      simpa [M₁, M₂] using congrArg (e S) hM
    · let D := E.symm s
      let M := (F.toDescentData f).objPreimage D
      have hMD : (F.toDescentData f).obj M = D :=
        IsDiscrete.eq_of_hom ((F.toDescentData f).objObjPreimageIso D).hom
      refine ⟨e S M, ?_⟩
      rw [← hE M, hMD]
      exact E.apply_symm_apply s
  · have hpre : Nonempty (F.toDescentData f).FullyFaithful := by
      rw [← Pseudofunctor.isPrestackFor_ofArrows_iff,
        isPrestackFor_ofArrows_iff_isSeparatedFor_of_equiv P e he f]
      exact (Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible P f |>.2 h).isSeparatedFor
    have hff := hpre.some
    have := hff.full
    have := hff.faithful
    have : (F.toDescentData f).EssSurj := ⟨fun D ↦ by
      obtain ⟨t, ht⟩ := h.2 (E D)
      let M := (e S).symm t
      refine ⟨M, ⟨eqToIso (E.injective ?_)⟩⟩
      rw [hE M]
      simpa [M] using ht⟩
    exact {}

end DiscreteDescent

end PaperLib.CategoryTheory.Pseudofunctor

namespace PaperLib.CategoryTheory.Presheaf

open PaperLib.CategoryTheory

section GeneralSite

variable {C : Type u} [Category.{v} C]

/-- The discrete pseudofunctor `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w}` attached to a contravariant
presheaf of types `P : Cᵒᵖ ⥤ Type w`, sending each object `S` to the discrete category on `P(S)`
and each morphism `f : T ⟶ S` to the functor induced by `P.map f.op`. -/
@[expose]
def discretePseudofunctor (P : Cᵒᵖ ⥤ Type w) :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w} :=
  (P ⋙ typeToCat.{w}).toPseudofunctor'

/-- Explicit formula for `discretePseudofunctor` via `Functor.toPseudofunctor'`. -/
lemma discretePseudofunctor_def (P : Cᵒᵖ ⥤ Type w) :
    discretePseudofunctor P = (P ⋙ typeToCat.{w}).toPseudofunctor' := rfl

/-- Fiber category of `discretePseudofunctor P` at `X`. -/
@[simp, grind =]
lemma discretePseudofunctor_obj (P : Cᵒᵖ ⥤ Type w) (X : LocallyDiscrete Cᵒᵖ) :
    (discretePseudofunctor P).obj X = Cat.of (Discrete (P.obj X.as)) := rfl

/-- Action of `discretePseudofunctor P` on a morphism `f : X ⟶ Y`. -/
@[simp, grind =]
lemma discretePseudofunctor_map (P : Cᵒᵖ ⥤ Type w) {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    (discretePseudofunctor P).map f =
      (Discrete.functor (Discrete.mk ∘ P.map f.as)).toCatHom := rfl

/-- Underlying section formula for pulling back an object along `discretePseudofunctor P`. -/
lemma discretePseudofunctor_map_toFunctor_obj (P : Cᵒᵖ ⥤ Type w) {X Y : LocallyDiscrete Cᵒᵖ}
    (f : X ⟶ Y) (s : (discretePseudofunctor P).obj X) :
    (((discretePseudofunctor P).map f).toFunctor.obj s).as = P.map f.as s.as := rfl

/-- A morphism of presheaves `α : P ⟶ Q` induces a strong transformation between their discrete
pseudofunctors `discretePseudofunctor P` and `discretePseudofunctor Q`. -/
@[expose]
def discretePseudofunctorMap {P Q : Cᵒᵖ ⥤ Type w} (α : P ⟶ Q) :
    Pseudofunctor.StrongTrans (discretePseudofunctor P) (discretePseudofunctor Q) where
  app X := (Discrete.functor (Discrete.mk ∘ α.app X.as)).toCatHom
  naturality {X Y} f := Cat.Hom.isoMk (Discrete.natIso fun x ↦
    Discrete.eqToIso (by
      change α.app Y.as (P.map f.as x.as) = Q.map f.as (α.app X.as x.as)
      exact NatTrans.naturality_apply α f.as x.as))
  naturality_naturality η := by
    obtain rfl := obj_ext_of_isDiscrete η
    ext x
    exact Discrete.hom_eq
  naturality_id X := by
    ext x
    exact Discrete.hom_eq
  naturality_comp f g := by
    ext x
    exact Discrete.hom_eq

/-- Component of the strong transformation `discretePseudofunctorMap α` at `X`. -/
@[simp, grind =]
lemma discretePseudofunctorMap_app {P Q : Cᵒᵖ ⥤ Type w} (α : P ⟶ Q)
    (X : LocallyDiscrete Cᵒᵖ) :
    (discretePseudofunctorMap α).app X =
      (Discrete.functor (Discrete.mk ∘ α.app X.as)).toCatHom := rfl

/-- Underlying section formula for the component of `discretePseudofunctorMap α` at `X`. -/
lemma discretePseudofunctorMap_app_toFunctor_obj {P Q : Cᵒᵖ ⥤ Type w} (α : P ⟶ Q)
    (X : LocallyDiscrete Cᵒᵖ) (s : (discretePseudofunctor P).obj X) :
    (((discretePseudofunctorMap α).app X).toFunctor.obj s).as = α.app X.as s.as := rfl

/-- Every fiber category of `discretePseudofunctor P` is a discrete category. -/
instance instIsDiscreteDiscretePseudofunctorObj (P : Cᵒᵖ ⥤ Type w)
    (X : LocallyDiscrete Cᵒᵖ) :
    IsDiscrete ((discretePseudofunctor P).obj X) :=
  inferInstanceAs (IsDiscrete (Discrete (P.obj X.as)))

/-- Every fiber category of `discretePseudofunctor P` is a groupoid. -/
instance instIsGroupoidDiscretePseudofunctorObj (P : Cᵒᵖ ⥤ Type w)
    (X : LocallyDiscrete Cᵒᵖ) :
    IsGroupoid ((discretePseudofunctor P).obj X) :=
  inferInstance

/-- Canonical bijection between objects of the descent category
`(discretePseudofunctor P).DescentData f` along a family `f : ∀ i, X i ⟶ S` and compatible families
of sections `Subtype (Presieve.Arrows.Compatible P f)`. -/
@[expose]
def discretePseudofunctorDescentDataEquiv (P : Cᵒᵖ ⥤ Type w)
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    (discretePseudofunctor P).DescentData f ≃ Subtype (Presieve.Arrows.Compatible P f) :=
  Pseudofunctor.descentDataEquivCompatibleOfEquiv P
    (fun _ ↦ discreteEquiv) (fun _ _ ↦ rfl) f

/-- The `i`-th section of `discretePseudofunctorDescentDataEquiv P f D` is `(D.obj i).as`. -/
@[simp, grind =]
lemma discretePseudofunctorDescentDataEquiv_apply_val (P : Cᵒᵖ ⥤ Type w)
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
    (D : (discretePseudofunctor P).DescentData f) (i : ι) :
    (discretePseudofunctorDescentDataEquiv P f D).val i = (D.obj i).as := rfl

/-- The `i`-th section underlying `(discretePseudofunctorDescentDataEquiv P f).symm s` is
`s.val i`. -/
@[simp, grind =]
lemma discretePseudofunctorDescentDataEquiv_symm_obj_as (P : Cᵒᵖ ⥤ Type w)
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
    (s : Subtype (Presieve.Arrows.Compatible P f)) (i : ι) :
    (((discretePseudofunctorDescentDataEquiv P f).symm s).obj i).as = s.val i := rfl

/-- `discretePseudofunctorDescentDataEquiv P f` sends the trivial descent datum `.ofObj M` to
`Presieve.Arrows.toCompatible P f M.as`. -/
@[simp, grind =]
lemma discretePseudofunctorDescentDataEquiv_ofObj (P : Cᵒᵖ ⥤ Type w)
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
    (M : (discretePseudofunctor P).obj (.mk (op S))) :
    discretePseudofunctorDescentDataEquiv P f (.ofObj M) =
      Presieve.Arrows.toCompatible P f M.as := by
  ext i
  rfl

/-- For any presheaf of types `P` and presieve `R` on `S`, `discretePseudofunctor P` satisfies
descent of morphisms for `R` if and only if `P` is separated for `R`. -/
@[simp, grind =]
theorem isPrestackFor_discretePseudofunctor_iff (P : Cᵒᵖ ⥤ Type w) {S : C} (R : Presieve S) :
    (discretePseudofunctor P).IsPrestackFor R ↔ Presieve.IsSeparatedFor P R := by
  obtain ⟨ι, X, f, rfl⟩ := Presieve.exists_eq_ofArrows R
  exact Pseudofunctor.isPrestackFor_ofArrows_iff_isSeparatedFor_of_equiv P
    (fun _ ↦ discreteEquiv) (fun _ _ ↦ rfl) f

/-- For any presheaf of types `P` and presieve `R` on `S`, `discretePseudofunctor P` satisfies
effective descent for `R` if and only if `P` satisfies the sheaf condition for `R`. -/
@[simp, grind =]
theorem isStackFor_discretePseudofunctor_iff (P : Cᵒᵖ ⥤ Type w) {S : C} (R : Presieve S) :
    (discretePseudofunctor P).IsStackFor R ↔ Presieve.IsSheafFor P R := by
  obtain ⟨ι, X, f, rfl⟩ := Presieve.exists_eq_ofArrows R
  exact Pseudofunctor.isStackFor_ofArrows_iff_isSheafFor_of_equiv P
    (fun _ ↦ discreteEquiv) (fun _ _ ↦ rfl) f

/-- Globally on a site `(C, J)`, `discretePseudofunctor P` is a prestack for `J` if and only if
`P` is a `J`-separated presheaf of types. -/
@[grind =]
theorem isPrestack_discretePseudofunctor_iff (P : Cᵒᵖ ⥤ Type w) (J : GrothendieckTopology C) :
    (discretePseudofunctor P).IsPrestack J ↔ Presieve.IsSeparated J P := by
  refine ⟨fun h S R hR ↦ ?_, fun h ↦ .of_isPrestackFor fun S R hR ↦ ?_⟩
  · have := h
    rw [← isPrestackFor_discretePseudofunctor_iff]
    exact (discretePseudofunctor P).isPrestackFor' (S := S) R hR
  · rw [isPrestackFor_discretePseudofunctor_iff]
    exact h (X := S) R hR

/-- Globally on a site `(C, J)`, `discretePseudofunctor P` is a stack for `J` if and only if
`P` is a `J`-sheaf of types (`Presieve.IsSheaf J P`). -/
@[grind =]
theorem isStack_discretePseudofunctor_iff (P : Cᵒᵖ ⥤ Type w) (J : GrothendieckTopology C) :
    (discretePseudofunctor P).IsStack J ↔ Presieve.IsSheaf J P := by
  refine ⟨fun h S R hR ↦ ?_, fun h ↦ .of_isStackFor fun S R hR ↦ ?_⟩
  · have := h
    rw [← isStackFor_discretePseudofunctor_iff]
    exact (discretePseudofunctor P).isStackFor' (S := S) R hR
  · rw [isStackFor_discretePseudofunctor_iff]
    exact h (X := S) R hR

/-- Categorical sheaf formulation of the discrete stack–sheaf dictionary: `discretePseudofunctor P`
is a stack for `J` if and only if `Presheaf.IsSheaf J P` holds. -/
theorem isStack_discretePseudofunctor_iff_isSheaf (P : Cᵒᵖ ⥤ Type w)
    (J : GrothendieckTopology C) :
    (discretePseudofunctor P).IsStack J ↔ Presheaf.IsSheaf J P := by
  rw [isStack_discretePseudofunctor_iff, ← isSheaf_iff_isSheaf_of_type]

/-- For any subcanonical Grothendieck topology `J` on `C`, the discrete pseudofunctor of every
representable presheaf `P : Cᵒᵖ ⥤ Type w` is a stack for `J`. -/
instance instIsStackDiscretePseudofunctorOfIsRepresentable (P : Cᵒᵖ ⥤ Type w)
    [P.IsRepresentable] (J : GrothendieckTopology C) [J.Subcanonical] :
    (discretePseudofunctor P).IsStack J :=
  (isStack_discretePseudofunctor_iff P J).2
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable P)

/-- For any subcanonical Grothendieck topology `J` on `C` and any object `X : C`, the discrete
pseudofunctor of `yoneda.obj X` is a stack for `J`. -/
instance instIsStackDiscretePseudofunctorYonedaObj (X : C)
    (J : GrothendieckTopology C) [J.Subcanonical] :
    (discretePseudofunctor (yoneda.obj X)).IsStack J :=
  inferInstance

end GeneralSite

end PaperLib.CategoryTheory.Presheaf

/-! ### 2. Object-Universe Lifting for `Cat` and Discrete Scheme Pseudofunctors -/

namespace PaperLib.CategoryTheory

section ULiftCat

attribute [local instance] uliftCategory

/-- Canonical functor `Cat.{v, u} ⥤ Cat.{v, max u w}` lifting object universes via `ULift.{w}` while
keeping morphism universes fixed. -/
@[expose]
def uliftCatFunctor : Cat.{v, u} ⥤ Cat.{v, max u w} where
  obj X := Cat.of (ULift.{w} X)
  map F := (ULift.downFunctor ⋙ F.toFunctor ⋙ ULift.upFunctor).toCatHom

/-- Explicit formula for `uliftCatFunctor`. -/
lemma uliftCatFunctor_def :
    uliftCatFunctor.{w, v, u} =
      { obj := fun X ↦ Cat.of (ULift.{w} X)
        map := fun F ↦ (ULift.downFunctor ⋙ F.toFunctor ⋙ ULift.upFunctor).toCatHom } := rfl

/-- Object action of the universe-lifting functor `uliftCatFunctor`. -/
@[simp, grind =]
lemma uliftCatFunctor_obj (X : Cat.{v, u}) :
    uliftCatFunctor.{w, v, u}.obj X = Cat.of (ULift.{w} X) := rfl

/-- Morphism action of the universe-lifting functor `uliftCatFunctor`. -/
@[simp, grind =]
lemma uliftCatFunctor_map {X Y : Cat.{v, u}} (F : X ⟶ Y) :
    uliftCatFunctor.{w, v, u}.map F =
      (ULift.downFunctor ⋙ F.toFunctor ⋙ ULift.upFunctor).toCatHom := rfl

/-- Object-universe lifting preserves discrete categories. -/
scoped instance instIsDiscreteULift {D : Type u} [Category.{v} D] [IsDiscrete D] :
    IsDiscrete (ULift.{w} D) where
  subsingleton X Y := inferInstanceAs (Subsingleton (X.down ⟶ Y.down))
  eq_of_hom f := ULift.ext (IsDiscrete.eq_of_hom (C := D) f)

end ULiftCat

end PaperLib.CategoryTheory

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory

section SchemeDiscrete

attribute [local instance] uliftCategory

/-- The discrete scheme pseudofunctor `SchPseudofunctor.{u}` attached to a contravariant presheaf of
sets `P : SchemePresheaf.{u}` on schemes, obtained by composing `typeToCat` with object-universe
lifting `uliftCatFunctor.{u + 1, u, u}` so that its fibers lie in `Cat.{u, u + 1}`. -/
@[expose]
def presheafSchPseudofunctor (P : SchemePresheaf.{u}) : SchPseudofunctor.{u} :=
  (P ⋙ typeToCat.{u} ⋙ uliftCatFunctor.{u + 1, u, u}).toPseudofunctor'

/-- Explicit formula for `presheafSchPseudofunctor`. -/
lemma presheafSchPseudofunctor_def (P : SchemePresheaf.{u}) :
    presheafSchPseudofunctor P =
      (P ⋙ typeToCat.{u} ⋙ uliftCatFunctor.{u + 1, u, u}).toPseudofunctor' := rfl

/-- Fiber category of `presheafSchPseudofunctor P` over a scheme `X`. -/
@[simp, grind =]
lemma presheafSchPseudofunctor_obj (P : SchemePresheaf.{u})
    (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (presheafSchPseudofunctor P).obj X = Cat.of (ULift.{u + 1} (Discrete (P.obj X.as))) := rfl

/-- Action of `presheafSchPseudofunctor P` on a morphism `f : X ⟶ Y`. -/
@[simp, grind =]
lemma presheafSchPseudofunctor_map (P : SchemePresheaf.{u})
    {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    (presheafSchPseudofunctor P).map f =
      (ULift.downFunctor ⋙ Discrete.functor (Discrete.mk ∘ P.map f.as) ⋙
        ULift.upFunctor).toCatHom := rfl

/-- Underlying section formula for pulling back an object along `presheafSchPseudofunctor P`. -/
lemma presheafSchPseudofunctor_map_toFunctor_obj (P : SchemePresheaf.{u})
    {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    (s : (presheafSchPseudofunctor P).obj X) :
    (((presheafSchPseudofunctor P).map f).toFunctor.obj s).down.as = P.map f.as s.down.as := rfl

/-- Every fiber category of `presheafSchPseudofunctor P` is a discrete category. -/
instance instIsDiscretePresheafSchPseudofunctorObj (P : SchemePresheaf.{u})
    (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsDiscrete ((presheafSchPseudofunctor P).obj X) :=
  inferInstanceAs (IsDiscrete (ULift.{u + 1} (Discrete (P.obj X.as))))

/-- Every fiber category of `presheafSchPseudofunctor P` is a groupoid. -/
instance instIsGroupoidPresheafSchPseudofunctorObj (P : SchemePresheaf.{u})
    (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsGroupoid ((presheafSchPseudofunctor P).obj X) :=
  inferInstance

/-- Equivalence of categories between the fiber of `presheafSchPseudofunctor P` over a scheme `T`
and the discrete category `Discrete (P.obj (op T))`. -/
@[expose]
def presheafSchPseudofunctorObjEquivalence (P : SchemePresheaf.{u}) (T : Scheme.{u}) :
    (presheafSchPseudofunctor P).obj (.mk (op T)) ≌ Discrete (P.obj (op T)) :=
  ULift.equivalence.symm

/-- Object action of the forward functor of `presheafSchPseudofunctorObjEquivalence P T`. -/
@[simp, grind =]
lemma presheafSchPseudofunctorObjEquivalence_functor_obj (P : SchemePresheaf.{u})
    (T : Scheme.{u}) (s : (presheafSchPseudofunctor P).obj (.mk (op T))) :
    (presheafSchPseudofunctorObjEquivalence P T).functor.obj s = s.down := rfl

/-- Object action of the inverse functor of `presheafSchPseudofunctorObjEquivalence P T`. -/
@[simp, grind =]
lemma presheafSchPseudofunctorObjEquivalence_inverse_obj (P : SchemePresheaf.{u})
    (T : Scheme.{u}) (s : Discrete (P.obj (op T))) :
    (presheafSchPseudofunctorObjEquivalence P T).inverse.obj s = ULift.up s := rfl

/-- Strong transformation between scheme discrete pseudofunctors induced by a natural transformation
`α : P ⟶ Q` of presheaves on `Scheme.{u}`. -/
@[expose]
def presheafSchPseudofunctorMap {P Q : SchemePresheaf.{u}} (α : P ⟶ Q) :
    Pseudofunctor.StrongTrans (presheafSchPseudofunctor P) (presheafSchPseudofunctor Q) where
  app X := (ULift.downFunctor ⋙ Discrete.functor (Discrete.mk ∘ α.app X.as) ⋙
    ULift.upFunctor).toCatHom
  naturality {X Y} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x ↦
      { hom := Discrete.eqToHom (by
          change α.app Y.as (P.map f.as x.down.as) = Q.map f.as (α.app X.as x.down.as)
          exact NatTrans.naturality_apply α f.as x.down.as)
        inv := Discrete.eqToHom (by
          change Q.map f.as (α.app X.as x.down.as) = α.app Y.as (P.map f.as x.down.as)
          exact (NatTrans.naturality_apply α f.as x.down.as).symm)
        hom_inv_id := Subsingleton.elim _ _
        inv_hom_id := Subsingleton.elim _ _ })
    fun {_ _} _ ↦ Subsingleton.elim _ _)
  naturality_naturality η := by
    obtain rfl := obj_ext_of_isDiscrete η
    ext x
    exact Subsingleton.elim _ _
  naturality_id X := by
    ext x
    exact Subsingleton.elim _ _
  naturality_comp f g := by
    ext x
    exact Subsingleton.elim _ _

/-- Component of the strong transformation `presheafSchPseudofunctorMap α` at `X`. -/
@[simp, grind =]
lemma presheafSchPseudofunctorMap_app {P Q : SchemePresheaf.{u}} (α : P ⟶ Q)
    (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (presheafSchPseudofunctorMap α).app X =
      (ULift.downFunctor ⋙ Discrete.functor (Discrete.mk ∘ α.app X.as) ⋙
        ULift.upFunctor).toCatHom := rfl

/-- Underlying section formula for the component of `presheafSchPseudofunctorMap α` at `X`. -/
lemma presheafSchPseudofunctorMap_app_toFunctor_obj {P Q : SchemePresheaf.{u}} (α : P ⟶ Q)
    (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : (presheafSchPseudofunctor P).obj X) :
    (((presheafSchPseudofunctorMap α).app X).toFunctor.obj s).down.as =
      α.app X.as s.down.as := rfl

/-- Canonical bijection between objects of the descent category
`(presheafSchPseudofunctor P).DescentData f` along a scheme morphism family `f : ∀ i, X i ⟶ S`
and compatible families `Subtype (Presieve.Arrows.Compatible P f)`. -/
@[expose]
def presheafSchPseudofunctorDescentDataEquiv (P : SchemePresheaf.{u})
    {ι : Type t} {S : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) :
    (presheafSchPseudofunctor P).DescentData f ≃ Subtype (Presieve.Arrows.Compatible P f) :=
  Pseudofunctor.descentDataEquivCompatibleOfEquiv P
    (fun _ ↦ Equiv.ulift.trans discreteEquiv) (fun _ _ ↦ rfl) f

/-- The `i`-th section of `presheafSchPseudofunctorDescentDataEquiv P f D` is
`(D.obj i).down.as`. -/
@[simp, grind =]
lemma presheafSchPseudofunctorDescentDataEquiv_apply_val (P : SchemePresheaf.{u})
    {ι : Type t} {S : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (D : (presheafSchPseudofunctor P).DescentData f) (i : ι) :
    (presheafSchPseudofunctorDescentDataEquiv P f D).val i = (D.obj i).down.as := rfl

/-- The `i`-th section underlying `(presheafSchPseudofunctorDescentDataEquiv P f).symm s` is
`s.val i`. -/
@[simp, grind =]
lemma presheafSchPseudofunctorDescentDataEquiv_symm_obj_down_as (P : SchemePresheaf.{u})
    {ι : Type t} {S : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (s : Subtype (Presieve.Arrows.Compatible P f)) (i : ι) :
    (((presheafSchPseudofunctorDescentDataEquiv P f).symm s).obj i).down.as = s.val i := rfl

/-- `presheafSchPseudofunctorDescentDataEquiv P f` sends the trivial descent datum `.ofObj M` to
`Presieve.Arrows.toCompatible P f M.down.as`. -/
@[simp, grind =]
lemma presheafSchPseudofunctorDescentDataEquiv_ofObj (P : SchemePresheaf.{u})
    {ι : Type t} {S : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (M : (presheafSchPseudofunctor P).obj (.mk (op S))) :
    presheafSchPseudofunctorDescentDataEquiv P f (.ofObj M) =
      Presieve.Arrows.toCompatible P f M.down.as := by
  ext i
  rfl

/-- For any presheaf of sets `P` on `Scheme.{u}` and presieve `R` on `S`,
`presheafSchPseudofunctor P` satisfies descent of morphisms for `R` if and only if `P` is separated
for `R`. -/
@[simp, grind =]
theorem isPrestackFor_presheafSchPseudofunctor_iff (P : SchemePresheaf.{u})
    {S : Scheme.{u}} (R : Presieve S) :
    (presheafSchPseudofunctor P).IsPrestackFor R ↔ Presieve.IsSeparatedFor P R := by
  obtain ⟨ι, X, f, rfl⟩ := Presieve.exists_eq_ofArrows R
  exact Pseudofunctor.isPrestackFor_ofArrows_iff_isSeparatedFor_of_equiv P
    (fun _ ↦ Equiv.ulift.trans discreteEquiv) (fun _ _ ↦ rfl) f

/-- For any presheaf of sets `P` on `Scheme.{u}` and presieve `R` on `S`,
`presheafSchPseudofunctor P` satisfies effective descent for `R` if and only if `P` satisfies the
sheaf condition for `R`. -/
@[simp, grind =]
theorem isStackFor_presheafSchPseudofunctor_iff (P : SchemePresheaf.{u})
    {S : Scheme.{u}} (R : Presieve S) :
    (presheafSchPseudofunctor P).IsStackFor R ↔ Presieve.IsSheafFor P R := by
  obtain ⟨ι, X, f, rfl⟩ := Presieve.exists_eq_ofArrows R
  exact Pseudofunctor.isStackFor_ofArrows_iff_isSheafFor_of_equiv P
    (fun _ ↦ Equiv.ulift.trans discreteEquiv) (fun _ _ ↦ rfl) f

/-- Globally on `(Scheme.{u}, J)`, `presheafSchPseudofunctor P` is a prestack for `J` if and only
if `P` is a `J`-separated presheaf of sets. -/
@[grind =]
theorem isPrestack_presheafSchPseudofunctor_iff (P : SchemePresheaf.{u})
    (J : GrothendieckTopology Scheme.{u}) :
    (presheafSchPseudofunctor P).IsPrestack J ↔ Presieve.IsSeparated J P := by
  refine ⟨fun h S R hR ↦ ?_, fun h ↦ .of_isPrestackFor fun S R hR ↦ ?_⟩
  · have := h
    rw [← isPrestackFor_presheafSchPseudofunctor_iff]
    exact (presheafSchPseudofunctor P).isPrestackFor' (S := S) R hR
  · rw [isPrestackFor_presheafSchPseudofunctor_iff]
    exact h (X := S) R hR

/-- Globally on `(Scheme.{u}, J)`, `presheafSchPseudofunctor P` is a stack for `J` if and only if
`P` is a `J`-sheaf of sets (`Presieve.IsSheaf J P`). -/
@[grind =]
theorem isStack_presheafSchPseudofunctor_iff (P : SchemePresheaf.{u})
    (J : GrothendieckTopology Scheme.{u}) :
    (presheafSchPseudofunctor P).IsStack J ↔ Presieve.IsSheaf J P := by
  refine ⟨fun h S R hR ↦ ?_, fun h ↦ .of_isStackFor fun S R hR ↦ ?_⟩
  · have := h
    rw [← isStackFor_presheafSchPseudofunctor_iff]
    exact (presheafSchPseudofunctor P).isStackFor' (S := S) R hR
  · rw [isStackFor_presheafSchPseudofunctor_iff]
    exact h (X := S) R hR

/-- Categorical sheaf formulation on `(Scheme.{u}, J)`: `presheafSchPseudofunctor P` is a stack for
`J` if and only if `Presheaf.IsSheaf J P` holds. -/
theorem isStack_presheafSchPseudofunctor_iff_isSheaf (P : SchemePresheaf.{u})
    (J : GrothendieckTopology Scheme.{u}) :
    (presheafSchPseudofunctor P).IsStack J ↔ Presheaf.IsSheaf J P := by
  rw [isStack_presheafSchPseudofunctor_iff, ← isSheaf_iff_isSheaf_of_type]

/-- For any subcanonical topology `J` on `Scheme.{u}`, the scheme discrete pseudofunctor of every
representable presheaf `P : SchemePresheaf.{u}` is a stack for `J`. -/
instance instIsStackPresheafSchPseudofunctorOfIsRepresentable (P : SchemePresheaf.{u})
    [P.IsRepresentable] (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical] :
    (presheafSchPseudofunctor P).IsStack J :=
  (isStack_presheafSchPseudofunctor_iff P J).2
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable P)

/-! ### 3. Representable Scheme Stacks on Subcanonical Topologies -/

/-- The representable scheme pseudofunctor `schemeSchPseudofunctor X : SchPseudofunctor.{u}` of a
scheme `X : Scheme.{u}`, defined as the universe-lifted discrete pseudofunctor of its functor of
points `yoneda.obj X`. -/
@[expose]
def schemeSchPseudofunctor (X : Scheme.{u}) : SchPseudofunctor.{u} :=
  presheafSchPseudofunctor (yoneda.obj X)

/-- Explicit formula for `schemeSchPseudofunctor`. -/
lemma schemeSchPseudofunctor_def (X : Scheme.{u}) :
    schemeSchPseudofunctor X = presheafSchPseudofunctor (yoneda.obj X) := rfl

/-- Fiber category of `schemeSchPseudofunctor X` over a test scheme `T`. -/
@[simp, grind =]
lemma schemeSchPseudofunctor_obj (X : Scheme.{u}) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (schemeSchPseudofunctor X).obj T = Cat.of (ULift.{u + 1} (Discrete (T.as.unop ⟶ X))) := rfl

/-- Pullback action of `schemeSchPseudofunctor X` on `T`-points is given by precomposition. -/
@[simp, grind =]
lemma schemeSchPseudofunctor_map_toFunctor_obj (X : Scheme.{u})
    {T₁ T₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T₁ ⟶ T₂)
    (g : (schemeSchPseudofunctor X).obj T₁) :
    (((schemeSchPseudofunctor X).map f).toFunctor.obj g).down.as =
      f.as.unop ≫ g.down.as := rfl

/-- Equivalence of categories between the fiber of `schemeSchPseudofunctor X` over a test scheme `T`
and the discrete category `Discrete (T ⟶ X)` on the `T`-points of `X`. -/
@[expose]
def schemeSchPseudofunctorObjEquivalence (X T : Scheme.{u}) :
    (schemeSchPseudofunctor X).obj (.mk (op T)) ≌ Discrete (T ⟶ X) :=
  presheafSchPseudofunctorObjEquivalence (yoneda.obj X) T

/-- Object action of the forward functor of `schemeSchPseudofunctorObjEquivalence X T`. -/
@[simp, grind =]
lemma schemeSchPseudofunctorObjEquivalence_functor_obj (X T : Scheme.{u})
    (g : (schemeSchPseudofunctor X).obj (.mk (op T))) :
    (schemeSchPseudofunctorObjEquivalence X T).functor.obj g = g.down := rfl

/-- Object action of the inverse functor of `schemeSchPseudofunctorObjEquivalence X T`. -/
@[simp, grind =]
lemma schemeSchPseudofunctorObjEquivalence_inverse_obj (X T : Scheme.{u})
    (g : Discrete (T ⟶ X)) :
    (schemeSchPseudofunctorObjEquivalence X T).inverse.obj g = ULift.up g := rfl

/-- Covariant functoriality of `schemeSchPseudofunctor`: a morphism of schemes `h : X ⟶ Y` induces
a strong transformation `schemeSchPseudofunctor X → schemeSchPseudofunctor Y` acting by
postcomposition on `T`-points. -/
@[expose]
def schemeSchPseudofunctorMap {X Y : Scheme.{u}} (h : X ⟶ Y) :
    Pseudofunctor.StrongTrans (schemeSchPseudofunctor X) (schemeSchPseudofunctor Y) :=
  presheafSchPseudofunctorMap (yoneda.map h)

/-- Explicit formula for `schemeSchPseudofunctorMap`. -/
lemma schemeSchPseudofunctorMap_def {X Y : Scheme.{u}} (h : X ⟶ Y) :
    schemeSchPseudofunctorMap h = presheafSchPseudofunctorMap (yoneda.map h) := rfl

/-- Component action of `schemeSchPseudofunctorMap h` on `T`-points is given by postcomposition. -/
@[simp, grind =]
lemma schemeSchPseudofunctorMap_app_toFunctor_obj {X Y : Scheme.{u}} (h : X ⟶ Y)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (g : (schemeSchPseudofunctor X).obj T) :
    (((schemeSchPseudofunctorMap h).app T).toFunctor.obj g).down.as = g.down.as ≫ h := rfl

/-- Every fiber category of `schemeSchPseudofunctor X` is a discrete category. -/
instance instIsDiscreteSchemeSchPseudofunctorObj (X : Scheme.{u})
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsDiscrete ((schemeSchPseudofunctor X).obj T) :=
  inferInstanceAs (IsDiscrete ((presheafSchPseudofunctor (yoneda.obj X)).obj T))

/-- Every fiber category of `schemeSchPseudofunctor X` is a groupoid. -/
instance instIsGroupoidSchemeSchPseudofunctorObj (X : Scheme.{u})
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsGroupoid ((schemeSchPseudofunctor X).obj T) :=
  inferInstance

/-- For every scheme `X : Scheme.{u}` and every subcanonical Grothendieck topology `J` on
`Scheme.{u}`, the representable scheme pseudofunctor `schemeSchPseudofunctor X` is a stack (in
groupoids) for `J`. -/
instance instIsStackSchemeSchPseudofunctor (X : Scheme.{u})
    (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical] :
    (schemeSchPseudofunctor X).IsStack J :=
  inferInstanceAs ((presheafSchPseudofunctor (yoneda.obj X)).IsStack J)

/-- Every representable scheme pseudofunctor `schemeSchPseudofunctor X` is an fpqc stack on
`Scheme.{u}`. -/
theorem isStack_schemeSchPseudofunctor_fpqcTopology (X : Scheme.{u}) :
    (schemeSchPseudofunctor X).IsStack Scheme.fpqcTopology :=
  inferInstance

/-- Every representable scheme pseudofunctor `schemeSchPseudofunctor X` is a pro-étale stack on
`Scheme.{u}`. -/
theorem isStack_schemeSchPseudofunctor_proetaleTopology (X : Scheme.{u}) :
    (schemeSchPseudofunctor X).IsStack Scheme.proetaleTopology :=
  inferInstance

/-- Every representable scheme pseudofunctor `schemeSchPseudofunctor X` is an fppf stack on
`Scheme.{u}`. -/
theorem isStack_schemeSchPseudofunctor_fppfTopology (X : Scheme.{u}) :
    (schemeSchPseudofunctor X).IsStack Scheme.fppfTopology :=
  inferInstance

/-- Every representable scheme pseudofunctor `schemeSchPseudofunctor X` is an étale stack on
`Scheme.{u}`. -/
theorem isStack_schemeSchPseudofunctor_etaleTopology (X : Scheme.{u}) :
    (schemeSchPseudofunctor X).IsStack Scheme.etaleTopology :=
  inferInstance

/-- Every representable scheme pseudofunctor `schemeSchPseudofunctor X` is a Nisnevich stack on
`Scheme.{u}`. -/
theorem isStack_schemeSchPseudofunctor_nisnevichTopology (X : Scheme.{u}) :
    (schemeSchPseudofunctor X).IsStack TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology :=
  inferInstance

/-- Every representable scheme pseudofunctor `schemeSchPseudofunctor X` is a Zariski stack on
`Scheme.{u}`. -/
theorem isStack_schemeSchPseudofunctor_zariskiTopology (X : Scheme.{u}) :
    (schemeSchPseudofunctor X).IsStack Scheme.zariskiTopology :=
  inferInstance

end SchemeDiscrete

end PaperLib.AlgebraicGeometry

/-! ### 4. Explicit `[Nontrivial]` Separation Witnesses on the Two-Point Discrete Space -/

namespace PaperLib.TopologicalSpace.Opens

open _root_.TopologicalSpace _root_.TopologicalSpace.Opens PaperLib.CategoryTheory.Presheaf

/-- The raw constant presheaf on the open-set site `Opens Bool` of the two-point discrete space
`Bool`, assigning the two-element set `Bool` to every open subset (including `⊥`). -/
@[expose]
def boolConstPresheaf : (Opens Bool)ᵒᵖ ⥤ Type :=
  (Functor.const (Opens Bool)ᵒᵖ).obj Bool

/-- Explicit formula for `boolConstPresheaf`. -/
lemma boolConstPresheaf_def :
    boolConstPresheaf = (Functor.const (Opens Bool)ᵒᵖ).obj Bool := rfl

/-- Every open subset is assigned `Bool` by `boolConstPresheaf`. -/
@[simp, grind =]
lemma boolConstPresheaf_obj (U : (Opens Bool)ᵒᵖ) :
    boolConstPresheaf.obj U = Bool := rfl

/-- Every restriction map of `boolConstPresheaf` is the identity on `Bool`. -/
@[simp, grind =]
lemma boolConstPresheaf_map {U V : (Opens Bool)ᵒᵖ} (i : U ⟶ V) :
    boolConstPresheaf.map i = 𝟙 Bool := rfl

/-- The constant presheaf `boolConstPresheaf` on the two-point discrete space `Bool` is not
separated for `Opens.grothendieckTopology Bool`, because `true ≠ false` over `⊥` agree vacuously on
the empty covering sieve. -/
theorem not_isSeparated_boolConstPresheaf :
    ¬ Presieve.IsSeparated (Opens.grothendieckTopology Bool) boolConstPresheaf := by
  intro hsep
  have hbot_mem : (⊥ : Sieve (⊥ : Opens Bool)) ∈ Opens.grothendieckTopology Bool ⊥ :=
    fun x hx ↦ False.elim (Set.notMem_empty x hx)
  have hsep_bot := hsep (⊥ : Sieve (⊥ : Opens Bool)) hbot_mem
  have heq : (true : boolConstPresheaf.obj (op ⊥)) = false :=
    hsep_bot.ext fun Y g hg ↦ False.elim hg
  exact Bool.noConfusion heq

/-- Separation witness (i): the discrete pseudofunctor of `boolConstPresheaf` on the `[Nontrivial]`
two-point discrete space `Bool` is valued in groupoids with discrete fibers, yet is *not* a
prestack for `Opens.grothendieckTopology Bool`. -/
theorem not_isPrestack_discretePseudofunctor_boolConstPresheaf :
    ¬ (discretePseudofunctor boolConstPresheaf).IsPrestack (Opens.grothendieckTopology Bool) := by
  rw [isPrestack_discretePseudofunctor_iff]
  exact not_isSeparated_boolConstPresheaf

/-- The presheaf of constant `Bool`-valued functions on `Opens Bool`: the empty open `⊥` maps to a
singleton, while every nonempty open subset maps to the two-element set of constant functions
`U → Bool` under restriction. -/
@[expose]
def boolConstFuncPresheaf : (Opens Bool)ᵒᵖ ⥤ Type where
  obj U := { f : ∀ x ∈ U.unop, Bool // ∀ x y hx hy, f x hx = f y hy }
  map {U V} i := ↾fun (s : { f : ∀ x ∈ U.unop, Bool // ∀ x y hx hy, f x hx = f y hy }) ↦
    (⟨fun x hx ↦ s.1 x (i.unop.le hx),
      fun x y hx hy ↦ s.2 x y (i.unop.le hx) (i.unop.le hy)⟩ :
      { f : ∀ x ∈ V.unop, Bool // ∀ x y hx hy, f x hx = f y hy })

/-- Explicit object formula for `boolConstFuncPresheaf`. -/
lemma boolConstFuncPresheaf_obj_def (U : (Opens Bool)ᵒᵖ) :
    boolConstFuncPresheaf.obj U =
      { f : ∀ x ∈ U.unop, Bool // ∀ x y hx hy, f x hx = f y hy } := rfl

/-- Restriction in `boolConstFuncPresheaf` is pointwise evaluation along the inclusion. -/
@[simp, grind =]
lemma boolConstFuncPresheaf_map_val {U V : (Opens Bool)ᵒᵖ} (i : U ⟶ V)
    (s : boolConstFuncPresheaf.obj U) (x : Bool) (hx : x ∈ V.unop) :
    (boolConstFuncPresheaf.map i s).1 x hx = s.1 x (i.unop.le hx) := rfl

/-- Over the empty open `⊥ : Opens Bool`, `boolConstFuncPresheaf` has a unique section. -/
scoped instance instUniqueBoolConstFuncPresheafBot :
    Unique (boolConstFuncPresheaf.obj (op ⊥)) where
  default := ⟨fun x hx ↦ False.elim (Set.notMem_empty x hx),
    fun x _ hx _ ↦ False.elim (Set.notMem_empty x hx)⟩
  uniq s := Subtype.ext (funext fun x ↦ funext fun hx ↦ by
    cases Set.notMem_empty x hx)

/-- Over the full space `⊤ : Opens Bool`, `boolConstFuncPresheaf` has at least two distinct
global sections (constant `true` and constant `false`). -/
scoped instance instNontrivialBoolConstFuncPresheafTop :
    Nontrivial (boolConstFuncPresheaf.obj (op ⊤)) where
  exists_pair_ne :=
    ⟨⟨fun _ _ ↦ true, fun _ _ _ _ ↦ rfl⟩,
     ⟨fun _ _ ↦ false, fun _ _ _ _ ↦ rfl⟩,
     fun h ↦ Bool.noConfusion (congr_fun (congr_fun (congrArg Subtype.val h) true) trivial)⟩

/-- `boolConstFuncPresheaf` is separated for `Opens.grothendieckTopology Bool`, since sections on
open sets are determined pointwise by open coverings. -/
theorem isSeparated_boolConstFuncPresheaf :
    Presieve.IsSeparated (Opens.grothendieckTopology Bool) boolConstFuncPresheaf := by
  intro U R hR x s₁ s₂ hs₁ hs₂
  refine Subtype.ext (funext fun b ↦ funext fun hb ↦ ?_)
  obtain ⟨V, f, hf, hbV⟩ := hR b hb
  have h₁ : s₁.1 b hb = (x f hf).1 b hbV :=
    congr_fun (congr_fun (congrArg Subtype.val (hs₁ f hf)) b) hbV
  have h₂ : s₂.1 b hb = (x f hf).1 b hbV :=
    congr_fun (congr_fun (congrArg Subtype.val (hs₂ f hf)) b) hbV
  exact h₁.trans h₂.symm

/-- `boolConstFuncPresheaf` is *not* a sheaf for `Opens.grothendieckTopology Bool`, because
assigning `true` on `{true}` and `false` on `{false}` is compatible on `{true} ∩ {false} = ∅`
but admits no constant global section on `Bool`. -/
theorem not_isSheaf_boolConstFuncPresheaf :
    ¬ Presieve.IsSheaf (Opens.grothendieckTopology Bool) boolConstFuncPresheaf := by
  intro hsh
  let U : Bool → Opens Bool := fun b ↦ ⟨{b}, isOpen_discrete _⟩
  let f : ∀ b : Bool, U b ⟶ ⊤ := fun _ ↦ homOfLE le_top
  have hmem : Sieve.ofArrows U f ∈ Opens.grothendieckTopology Bool ⊤ :=
    fun b _ ↦ ⟨U b, f b, Sieve.ofArrows_mk U f b, rfl⟩
  have hfor := hsh.isSheafFor (Presieve.ofArrows U f) hmem
  rw [Presieve.isSheafFor_arrows_iff] at hfor
  let fam : ∀ b : Bool, boolConstFuncPresheaf.obj (op (U b)) :=
    fun b ↦ ⟨fun _ _ ↦ b, fun _ _ _ _ ↦ rfl⟩
  have hcompat : Presieve.Arrows.Compatible boolConstFuncPresheaf f fam := by
    intro b₁ b₂ Z g₁ g₂
    refine fun _ ↦ Subtype.ext (funext fun z ↦ funext fun hz ↦ ?_)
    have hz₁ : z ∈ ({b₁} : Set Bool) := g₁.le hz
    have hz₂ : z ∈ ({b₂} : Set Bool) := g₂.le hz
    exact (Set.mem_singleton_iff.mp hz₁).symm.trans (Set.mem_singleton_iff.mp hz₂)
  obtain ⟨t, ht, -⟩ := hfor fam hcompat
  have htrue : t.1 true trivial = true :=
    congr_fun (congr_fun (congrArg Subtype.val (ht true)) true) rfl
  have hfalse : t.1 false trivial = false :=
    congr_fun (congr_fun (congrArg Subtype.val (ht false)) false) rfl
  have hconst := t.2 true false trivial trivial
  rw [htrue, hfalse] at hconst
  exact Bool.noConfusion hconst

/-- Separation witness (ii, positive part): the discrete pseudofunctor of `boolConstFuncPresheaf`
is a prestack for `Opens.grothendieckTopology Bool`. -/
theorem isPrestack_discretePseudofunctor_boolConstFuncPresheaf :
    (discretePseudofunctor boolConstFuncPresheaf).IsPrestack (Opens.grothendieckTopology Bool) :=
  (isPrestack_discretePseudofunctor_iff _ _).2 isSeparated_boolConstFuncPresheaf

/-- Separation witness (ii, negative part): the discrete pseudofunctor of `boolConstFuncPresheaf`
is *not* a stack for `Opens.grothendieckTopology Bool`. -/
theorem not_isStack_discretePseudofunctor_boolConstFuncPresheaf :
    ¬ (discretePseudofunctor boolConstFuncPresheaf).IsStack (Opens.grothendieckTopology Bool) := by
  rw [isStack_discretePseudofunctor_iff]
  exact not_isSheaf_boolConstFuncPresheaf

/-- Combined separation theorem on the `[Nontrivial]` two-point discrete space `Bool`: there exist
presheaves `P₁, P₂ : (Opens Bool)ᵒᵖ ⥤ Type` with nontrivial global section types such that
`discretePseudofunctor P₁` fails the prestack condition while `discretePseudofunctor P₂` satisfies
the prestack condition yet fails effective descent (`IsStack`). -/
private theorem exists_discretePseudofunctor_sep_witnesses :
    ∃ P₁ P₂ : (Opens Bool)ᵒᵖ ⥤ Type,
      Nontrivial (P₁.obj (op ⊤)) ∧ Nontrivial (P₂.obj (op ⊤)) ∧
      ¬ (discretePseudofunctor P₁).IsPrestack (Opens.grothendieckTopology Bool) ∧
      (discretePseudofunctor P₂).IsPrestack (Opens.grothendieckTopology Bool) ∧
      ¬ (discretePseudofunctor P₂).IsStack (Opens.grothendieckTopology Bool) :=
  ⟨boolConstPresheaf, boolConstFuncPresheaf, inferInstanceAs (Nontrivial Bool), inferInstance,
    not_isPrestack_discretePseudofunctor_boolConstPresheaf,
    isPrestack_discretePseudofunctor_boolConstFuncPresheaf,
    not_isStack_discretePseudofunctor_boolConstFuncPresheaf⟩

end PaperLib.TopologicalSpace.Opens
