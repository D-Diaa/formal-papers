module

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.FinitelyWellComplete
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Epireflective Subcategories, Hulls, and Simplicity in Topological Categories

This module develops the theory of epireflective subcategories, epireflective hulls, and simple
epireflective subcategories (in the sense of Adámek–Herrlich–Strecker and Wyler), first in an
arbitrary category `C` and then in any category `B` topological over `Type u` via `U : B ⥤ Type u`.

## Main declarations

- `PaperLib.CategoryTheory.ObjectProperty.IsEpireflective`,
  `PaperLib.CategoryTheory.ObjectProperty.epireflectiveHull`,
  `PaperLib.CategoryTheory.ObjectProperty.IsSimple`: epireflective object properties, their
  adjunction interface (`IsEpireflective.reflective`, `IsEpireflective.of_reflective`),
  epireflective hulls, and simple epireflective subcategories.
- `PaperLib.CategoryTheory.ObjectProperty.IsClosedUnderTypeProducts`,
  `PaperLib.CategoryTheory.ObjectProperty.IsClosedUnderStrongSubobjects`, and
  `isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects` (in
  `PaperLib.CategoryTheory.ObjectProperty`): closure under `Type u`-indexed products and strong
  subobjects, and the characterization of epireflective subcategories in categories topological
  over `Type u`.
- `PaperLib.CategoryTheory.ObjectProperty.isEpireflective_epireflectiveHull`,
  `PaperLib.CategoryTheory.ObjectProperty.epireflectiveHull_iff_exists_strongMono_piObj`:
  epireflectivity of the epireflective hull and its explicit strong-subobject-of-product
  description.
- `PaperLib.CategoryTheory.ObjectProperty.isSimple_iff_exists_monoInitialSource`,
  `PaperLib.CategoryTheory.ObjectProperty.isSimple_of_exists_initialSource_of_indiscretePair`:
  initial-source and indiscrete-pair characterizations of simple epireflective subcategories.
- `PaperLib.CategoryTheory.MarkedSet.allTrue`,
  `PaperLib.CategoryTheory.MarkedSet.homogeneousMark`,
  `PaperLib.CategoryTheory.MarkedSet.existsTrue`,
  `PaperLib.CategoryTheory.MarkedSet.atMostOneFalse`, and
  `PaperLib.CategoryTheory.exists_isEpireflective_nontrivial`,
  `PaperLib.CategoryTheory.exists_not_isEpireflective_nontrivial`,
  `PaperLib.CategoryTheory.exists_isSimple_nontrivial`,
  `PaperLib.CategoryTheory.exists_isEpireflective_not_isSimple_nontrivial`: positive and negative
  nontrivial witnesses in `PaperLib.CategoryTheory.MarkedSet.{u}`.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace PaperLib.CategoryTheory

section PiObjEquiv

universe v u u'

private noncomputable def piObjEquiv {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)
    [TopologicalOver U] {J : Type u} (X : J → B) [Limits.HasProduct X] :
    U.obj (Limits.piObj X) ≃ (∀ j : J, U.obj (X j)) :=
  have : Limits.PreservesLimitsOfSize.{u, u} U := TopologicalOver.preservesLimitsOfSize U
  (Limits.IsLimit.conePointUniqueUpToIso (Limits.isLimitOfHasProductOfPreservesLimit U X)
    (Limits.Types.productLimitCone.{u, u} (fun j ↦ U.obj (X j))).isLimit).toEquiv

private lemma piObjEquiv_apply {B : Type u'} [Category.{v} B] (U : B ⥤ Type u) [TopologicalOver U]
    {J : Type u} (X : J → B) [Limits.HasProduct X] (p : U.obj (Limits.piObj X)) (j : J) :
    piObjEquiv U X p j = U.map (Limits.Pi.π X j) p := by
  have : Limits.PreservesLimitsOfSize.{u, u} U := TopologicalOver.preservesLimitsOfSize U
  exact ConcreteCategory.congr_hom (Limits.IsLimit.conePointUniqueUpToIso_hom_comp
    (Limits.isLimitOfHasProductOfPreservesLimit U X)
    (Limits.Types.productLimitCone.{u, u} (fun j ↦ U.obj (X j))).isLimit ⟨j⟩) p

end PiObjEquiv

namespace ObjectProperty

section GeneralEpireflective

universe w v u'

variable {C : Type u'} [Category.{v} C]

/-- An object property `P : ObjectProperty C` is *epireflective* if it is closed under
isomorphisms and every object `B₀ : C` admits an epimorphic reflection `u : B₀ ⟶ A` with `P A`
through which every morphism `f : B₀ ⟶ A'` with `P A'` factors uniquely. -/
def IsEpireflective (P : ObjectProperty C) : Prop :=
  P.IsClosedUnderIsomorphisms ∧ ∀ B₀ : C, ∃ (A : C) (_ : P A) (u : B₀ ⟶ A),
    Epi u ∧ ∀ ⦃A' : C⦄, P A' → ∀ f : B₀ ⟶ A', ∃! g : A ⟶ A', u ≫ g = f

/-- Unfolding characterization of `PaperLib.CategoryTheory.ObjectProperty.IsEpireflective`. -/
@[grind =]
lemma isEpireflective_iff (P : ObjectProperty C) :
    IsEpireflective P ↔ P.IsClosedUnderIsomorphisms ∧ ∀ B₀ : C, ∃ (A : C) (_ : P A) (u : B₀ ⟶ A),
      Epi u ∧ ∀ ⦃A' : C⦄, P A' → ∀ f : B₀ ⟶ A', ∃! g : A ⟶ A', u ≫ g = f := by rfl

/-- Every epireflective object property is closed under isomorphisms. -/
lemma IsEpireflective.isClosedUnderIsomorphisms {P : ObjectProperty C} (hP : IsEpireflective P) :
    P.IsClosedUnderIsomorphisms := hP.1

/-- An epireflective object property `P : ObjectProperty C` yields a `Reflective P.ι` adjunction. -/
@[instance_reducible]
noncomputable def IsEpireflective.reflective {P : ObjectProperty C} (hP : IsEpireflective P) :
    Reflective P.ι := by
  let R (B₀ : C) : P.FullSubcategory := ⟨(hP.2 B₀).choose, (hP.2 B₀).choose_spec.choose⟩
  let η (B₀ : C) : B₀ ⟶ (R B₀).obj := (hP.2 B₀).choose_spec.choose_spec.choose
  let huniv (B₀ : C) := (hP.2 B₀).choose_spec.choose_spec.choose_spec.2
  let e (B₀ : C) (X : P.FullSubcategory) : (R B₀ ⟶ X) ≃ (B₀ ⟶ P.ι.obj X) :=
    { toFun := fun g ↦ η B₀ ≫ g.hom
      invFun := fun f ↦ ObjectProperty.homMk (huniv B₀ X.property f).choose
      left_inv := fun g ↦ ObjectProperty.hom_ext P
        ((huniv B₀ X.property (η B₀ ≫ g.hom)).choose_spec.2 g.hom rfl).symm
      right_inv := fun f ↦ (huniv B₀ X.property f).choose_spec.1 }
  have he : ∀ (B₀ : C) (X Y : P.FullSubcategory) (g : X ⟶ Y) (h : R B₀ ⟶ X),
      e B₀ Y (h ≫ g) = e B₀ X h ≫ P.ι.map g := fun B₀ _ _ g h ↦ (assoc (η B₀) h.hom g.hom).symm
  exact ⟨Adjunction.leftAdjointOfEquiv e he, Adjunction.adjunctionOfEquivLeft e he⟩

/-- For any epireflective `P` with `[Reflective P.ι]`, every reflection unit component is epi. -/
lemma IsEpireflective.epi_unit {P : ObjectProperty C} (hP : IsEpireflective P) [Reflective P.ι]
    (B₀ : C) : Epi ((reflectorAdjunction P.ι).unit.app B₀) := by
  obtain ⟨A, hA, u, hepi, huniv⟩ := hP.2 B₀
  let adj := reflectorAdjunction P.ι; let L := reflector P.ι
  obtain ⟨g, hg, -⟩ := huniv (L.obj B₀).property (adj.unit.app B₀)
  let k : L.obj B₀ ⟶ ⟨A, hA⟩ := (adj.homEquiv B₀ ⟨A, hA⟩).symm u
  have hk : adj.unit.app B₀ ≫ k.hom = u := by
    simpa [k] using (Adjunction.homEquiv_unit adj B₀ ⟨A, hA⟩ k).symm
  have hgk : g ≫ k.hom = 𝟙 A := by
    refine ((huniv hA u).choose_spec.2 (g ≫ k.hom) ?_).trans
      ((huniv hA u).choose_spec.2 (𝟙 A) (comp_id u)).symm
    dsimp only; rw [← assoc, hg, hk]
  have hkg : k.hom ≫ g = 𝟙 (L.obj B₀).obj := by
    have h₁ : (adj.homEquiv B₀ (L.obj B₀)) (ObjectProperty.homMk (k.hom ≫ g)) =
        adj.unit.app B₀ := by
      rw [Adjunction.homEquiv_unit]; change adj.unit.app B₀ ≫ (k.hom ≫ g) = adj.unit.app B₀
      rw [← assoc, hk, hg]
    have h₂ : (adj.homEquiv B₀ (L.obj B₀)) (𝟙 (L.obj B₀)) = adj.unit.app B₀ := by
      rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]; exact comp_id _
    exact congrArg InducedCategory.Hom.hom
      ((adj.homEquiv B₀ (L.obj B₀)).injective (h₁.trans h₂.symm))
  have : IsIso g := ⟨⟨k.hom, hgk, hkg⟩⟩
  rw [← hg]; exact epi_comp u g

/-- Construct `IsEpireflective P` from `[P.IsClosedUnderIsomorphisms]`, `[Reflective P.ι]`, and
epimorphicity of all reflection unit components. -/
lemma IsEpireflective.of_reflective {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    [Reflective P.ι] (hepi : ∀ B₀ : C, Epi ((reflectorAdjunction P.ι).unit.app B₀)) :
    IsEpireflective P := by
  refine ⟨inferInstance, fun B₀ ↦ ?_⟩
  let adj := reflectorAdjunction P.ι; let L := reflector P.ι
  refine ⟨(L.obj B₀).obj, (L.obj B₀).property, adj.unit.app B₀, hepi B₀, fun A' hA' f ↦ ?_⟩
  let g₀ : L.obj B₀ ⟶ ⟨A', hA'⟩ := (adj.homEquiv B₀ ⟨A', hA'⟩).symm f
  refine ⟨g₀.hom, by simpa [g₀] using (Adjunction.homEquiv_unit adj B₀ ⟨A', hA'⟩ g₀).symm,
    fun g hg ↦ ?_⟩
  have hg' : (adj.homEquiv B₀ ⟨A', hA'⟩) (ObjectProperty.homMk g) = f := by
    rw [Adjunction.homEquiv_unit]; exact hg
  exact congrArg InducedCategory.Hom.hom ((adj.homEquiv B₀ ⟨A', hA'⟩).eq_symm_apply.mpr hg')

/-- Every epireflective object property is closed under arbitrary existing products. -/
lemma IsEpireflective.prop_piObj {P : ObjectProperty C} (hP : IsEpireflective P) {J : Type w}
    (X : J → C) [Limits.HasProduct X] (hX : ∀ j, P (X j)) : P (Limits.piObj X) := by
  obtain ⟨A, hA, u, hepi, huniv⟩ := hP.2 (Limits.piObj X)
  let v : A ⟶ Limits.piObj X := Limits.Pi.lift fun j ↦ (huniv (hX j) (Limits.Pi.π X j)).choose
  have huv : u ≫ v = 𝟙 (Limits.piObj X) := Limits.Pi.hom_ext _ _ fun j ↦ by
    rw [assoc, Limits.Pi.lift_comp_π, (huniv (hX j) (Limits.Pi.π X j)).choose_spec.1, id_comp]
  have hvu : v ≫ u = 𝟙 A := (cancel_epi u).1 (by rw [← assoc, huv, id_comp, comp_id])
  have : IsIso u := ⟨⟨v, huv, hvu⟩⟩
  exact hP.isClosedUnderIsomorphisms.of_iso (asIso u).symm hA

/-- Every epireflective object property is closed under strong monomorphisms. -/
lemma IsEpireflective.prop_of_strongMono {P : ObjectProperty C} (hP : IsEpireflective P)
    {A B₀ : C} (m : A ⟶ B₀) [StrongMono m] (hB₀ : P B₀) : P A := by
  obtain ⟨R, hR, u, hepi, huniv⟩ := hP.2 A; obtain ⟨g, hg, -⟩ := huniv hB₀ m
  have hsq : CommSq (𝟙 A) u m g := ⟨by rw [id_comp, hg]⟩
  have hwu : u ≫ hsq.lift = 𝟙 A := hsq.fac_left
  have hw_inv : hsq.lift ≫ u = 𝟙 R := (cancel_epi u).1 (by rw [← assoc, hwu, id_comp, comp_id])
  have : IsIso u := ⟨⟨hsq.lift, hwu, hw_inv⟩⟩
  exact hP.isClosedUnderIsomorphisms.of_iso (asIso u).symm hR

/-- The *epireflective hull* of `P : ObjectProperty C`: the intersection of all epireflective
object properties containing `P`. -/
def epireflectiveHull (P : ObjectProperty C) : ObjectProperty C :=
  fun B₀ ↦ ∀ Q : ObjectProperty C, IsEpireflective Q → P ≤ Q → Q B₀

/-- Definitional unfolding of `PaperLib.CategoryTheory.ObjectProperty.epireflectiveHull`. -/
lemma epireflectiveHull_def (P : ObjectProperty C) :
    epireflectiveHull P =
      fun B₀ ↦ ∀ Q : ObjectProperty C, IsEpireflective Q → P ≤ Q → Q B₀ := by rfl

/-- Evaluating `epireflectiveHull P` at an object `B₀ : C`. -/
@[simp, grind =]
lemma epireflectiveHull_apply (P : ObjectProperty C) (B₀ : C) :
    epireflectiveHull P B₀ ↔ ∀ Q : ObjectProperty C, IsEpireflective Q → P ≤ Q → Q B₀ := by rfl

/-- Every object property `P` is contained in its epireflective hull `epireflectiveHull P`. -/
lemma le_epireflectiveHull (P : ObjectProperty C) : P ≤ epireflectiveHull P :=
  fun _ h _ _ hPQ ↦ hPQ _ h

/-- Any epireflective object property `Q` containing `P` contains `epireflectiveHull P`. -/
lemma epireflectiveHull_minimal {P Q : ObjectProperty C} (hQ : IsEpireflective Q) (hPQ : P ≤ Q) :
    epireflectiveHull P ≤ Q := fun _ h ↦ h Q hQ hPQ

/-- Monotonicity of `epireflectiveHull`. -/
lemma epireflectiveHull_monotone {P Q : ObjectProperty C} (hPQ : P ≤ Q) :
    epireflectiveHull P ≤ epireflectiveHull Q := fun _ h R hR hQR ↦ h R hR (hPQ.trans hQR)

/-- The epireflective hull of any object property is closed under isomorphisms. -/
lemma epireflectiveHull_isoClosed (P : ObjectProperty C) :
    (epireflectiveHull P).IsClosedUnderIsomorphisms :=
  ⟨fun e hX Q hQ hPQ ↦ hQ.isClosedUnderIsomorphisms.of_iso e (hX Q hQ hPQ)⟩

instance instIsClosedUnderIsomorphismsEpireflectiveHull (P : ObjectProperty C) :
    (epireflectiveHull P).IsClosedUnderIsomorphisms := epireflectiveHull_isoClosed P

/-- An epireflective object property coincides with its own epireflective hull. -/
lemma epireflectiveHull_eq_self {P : ObjectProperty C} (hP : IsEpireflective P) :
    epireflectiveHull P = P :=
  le_antisymm (epireflectiveHull_minimal hP (le_refl P)) (le_epireflectiveHull P)

/-- An object property `P : ObjectProperty C` is *simple* if `P` is epireflective and there exists
`A₀ : C` with `P A₀` such that `P` is contained in every epireflective property containing `A₀`. -/
def IsSimple (P : ObjectProperty C) : Prop :=
  IsEpireflective P ∧ ∃ A₀ : C, P A₀ ∧ ∀ Q : ObjectProperty C, IsEpireflective Q → Q A₀ → P ≤ Q

/-- Unfolding characterization of `PaperLib.CategoryTheory.ObjectProperty.IsSimple`. -/
@[grind =]
lemma isSimple_iff (P : ObjectProperty C) :
    IsSimple P ↔ IsEpireflective P ∧
      ∃ A₀ : C, P A₀ ∧ ∀ Q : ObjectProperty C, IsEpireflective Q → Q A₀ → P ≤ Q := by rfl

/-- Every simple object property is epireflective. -/
lemma IsSimple.isEpireflective {P : ObjectProperty C} (hP : IsSimple P) :
    IsEpireflective P := hP.1

/-- An epireflective property generated by `A₀` equals the hull of its isomorphism class. -/
lemma IsEpireflective.eq_epireflectiveHull_iso {P : ObjectProperty C} (hP : IsEpireflective P)
    {A₀ : C} (hA₀ : P A₀) (hmin : ∀ Q : ObjectProperty C, IsEpireflective Q → Q A₀ → P ≤ Q) :
    P = epireflectiveHull (fun B ↦ Nonempty (B ≅ A₀)) := by
  refine le_antisymm (fun X hX Q hQ hisoQ ↦ hmin Q hQ (hisoQ A₀ ⟨Iso.refl A₀⟩) X hX)
    (epireflectiveHull_minimal hP fun B ⟨e⟩ ↦ hP.isClosedUnderIsomorphisms.of_iso e.symm hA₀)

/-- A simple epireflective property equals the hull of the isomorphism class of a generator. -/
lemma IsSimple.eq_epireflectiveHull_iso {P : ObjectProperty C} (hP : IsSimple P) :
    ∃ A₀ : C, P A₀ ∧ P = epireflectiveHull (fun B ↦ Nonempty (B ≅ A₀)) :=
  let ⟨A₀, hA₀, hmin⟩ := hP.2; ⟨A₀, hA₀, hP.isEpireflective.eq_epireflectiveHull_iso hA₀ hmin⟩

end GeneralEpireflective

section ClosureProperties

universe u v u'

variable {B : Type u'} [Category.{v} B]

/-- `P : ObjectProperty B` is *closed under `Type u`-indexed products* if whenever `J : Type u`
and `X : J → B` admits `Limits.piObj X`, `∀ j, P (X j)` implies `P (Limits.piObj X)`. -/
def IsClosedUnderTypeProducts (P : ObjectProperty B) : Prop :=
  ∀ (J : Type u) (X : J → B) [Limits.HasProduct X], (∀ j, P (X j)) → P (Limits.piObj X)

/-- Unfolding characterization of
`PaperLib.CategoryTheory.ObjectProperty.IsClosedUnderTypeProducts`. -/
@[grind =]
lemma isClosedUnderTypeProducts_iff (P : ObjectProperty B) :
    IsClosedUnderTypeProducts.{u} P ↔
      ∀ (J : Type u) (X : J → B) [Limits.HasProduct X], (∀ j, P (X j)) → P (Limits.piObj X) := by
  rfl

/-- `P : ObjectProperty B` is *closed under strong subobjects* if whenever `m : A ⟶ B₀` is a
strong monomorphism and `P B₀` holds, `P A` holds. -/
def IsClosedUnderStrongSubobjects (P : ObjectProperty B) : Prop :=
  ∀ ⦃A B₀ : B⦄ (m : A ⟶ B₀), StrongMono m → P B₀ → P A

/-- Unfolding characterization of
`PaperLib.CategoryTheory.ObjectProperty.IsClosedUnderStrongSubobjects`. -/
@[grind =]
lemma isClosedUnderStrongSubobjects_iff (P : ObjectProperty B) :
    IsClosedUnderStrongSubobjects P ↔
      ∀ ⦃A B₀ : B⦄ (m : A ⟶ B₀), StrongMono m → P B₀ → P A := by
  rfl

/-- Any object property closed under strong subobjects is closed under isomorphisms. -/
lemma IsClosedUnderStrongSubobjects.isClosedUnderIsomorphisms {P : ObjectProperty B}
    (hP : IsClosedUnderStrongSubobjects P) : P.IsClosedUnderIsomorphisms :=
  ⟨fun e hX ↦ hP e.inv inferInstance hX⟩

end ClosureProperties

section TopologicalOverCharacterization

universe v u u'

variable {B : Type u'} [Category.{v} B]

private lemma strongMono_piMap {J : Type u} {X Y : J → B} [Limits.HasProduct X]
    [Limits.HasProduct Y] (m : ∀ j, X j ⟶ Y j) (hm : ∀ j, StrongMono (m j)) :
    StrongMono (Limits.Pi.map m) where
  mono := inferInstance
  rlp {A C₀} e _ :=
    { sq_hasLift := fun {f g} sq ↦ by
        have hlift (j : J) : CommSq (f ≫ Limits.Pi.π X j) e (m j) (g ≫ Limits.Pi.π Y j) :=
          ⟨by rw [assoc, ← Limits.Pi.map_π, ← assoc, sq.w, assoc]⟩
        have hsq (j : J) := (hm j).rlp e
        refine CommSq.HasLift.mk' ⟨Limits.Pi.lift fun j ↦ (hlift j).lift,
          Limits.Pi.hom_ext _ _ fun j ↦ by rw [assoc, Limits.Pi.lift_comp_π, (hlift j).fac_left],
          Limits.Pi.hom_ext _ _ fun j ↦ by
            rw [assoc, Limits.Pi.map_π, ← assoc, Limits.Pi.lift_comp_π, (hlift j).fac_right]⟩ }

private lemma exists_epi_factor_strongSubobject (U : B ⥤ Type u) [TopologicalOver U]
    {A B₀ : B} (f : A ⟶ B₀) :
    ∃ (S : StrongSubobject B₀) (e : A ⟶ (S.1 : B)),
      Epi e ∧ e ≫ S.1.arrow = f ∧ Set.range (U.map S.1.arrow) = Set.range (U.map f) := by
  let S := (TopologicalOver.strongSubobjectOrderIso U B₀).symm (Set.range (U.map f))
  have hrange := TopologicalOver.range_map_strongSubobjectOrderIso_symm_apply U B₀
    (Set.range (U.map f))
  have hm_init := (TopologicalOver.strongMono_iff_isInitialInjection U S.1.arrow).1 S.2
  obtain ⟨e, he, -⟩ := hm_init.existsUnique_factor f hrange.symm.subset
  have he_surj : Function.Surjective (U.map e) := fun y ↦ by
    have hy : U.map S.1.arrow y ∈ Set.range (U.map f) := hrange ▸ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy; refine ⟨x, hm_init.injective ?_⟩
    have hcomp := ConcreteCategory.congr_hom (congrArg U.map he) x
    rw [Functor.map_comp, types_comp_apply] at hcomp; exact hcomp.trans hx
  exact ⟨S, e, (TopologicalOver.epi_iff_surjective_map U e).2 he_surj, he, hrange⟩

private lemma exists_lift_quot_of_epi (U : B ⥤ Type u) [TopologicalOver U] {A I : B} (e : A ⟶ I)
    [Epi e] :
    ∃ (I' : B) (eI' : U.obj I' = Quot (fun x y : U.obj A ↦ U.map e x = U.map e y))
      (ι : I' ≅ I) (q : A ⟶ I'), q ≫ ι.hom = e ∧ ∀ x : U.obj A,
        U.map q x = eI'.symm ▸ Quot.mk (fun x y : U.obj A ↦ U.map e x = U.map e y) x := by
  let r : U.obj A → U.obj A → Prop := fun x y ↦ U.map e x = U.map e y
  have hbij : Function.Bijective (Quot.lift (U.map e) fun _ _ h ↦ h) :=
    ⟨fun a b hab ↦ by induction a using Quot.ind; induction b using Quot.ind; exact Quot.sound hab,
     fun y ↦ let ⟨x, hx⟩ := (TopologicalOver.epi_iff_surjective_map U e).1 inferInstance y
       ⟨Quot.mk r x, hx⟩⟩
  let φ : Quot r ≃ U.obj I := Equiv.ofBijective _ hbij
  let src : Unit → Quot r → U.obj I := fun _ ↦ φ
  let I' := TopologicalOver.initialLiftObj U src
  let eI' : U.obj I' = Quot r := TopologicalOver.initialLiftMapObj U src
  have hInit := TopologicalOver.isInitialLift_initialLift U src
  obtain ⟨ιInv, hιInv⟩ := hInit.exists_lift (fun y ↦ eI'.symm ▸ φ.symm y) fun _ ↦ ⟨𝟙 I, fun y ↦ by
    rw [hInit.map_apply]; dsimp [src]
    simpa only [eqRec_eq_cast, cast_cast, cast_eq, CategoryTheory.Functor.map_id,
      types_id_apply] using (φ.apply_symm_apply y).symm⟩
  have hhom_inv : TopologicalOver.initialLiftHom U src () ≫ ιInv = 𝟙 I' :=
    U.map_injective <| ConcreteCategory.hom_ext _ _ fun x ↦ by
      rw [Functor.map_comp, types_comp_apply, hιInv, hInit.map_apply,
        CategoryTheory.Functor.map_id, types_id_apply]
      dsimp [src]; rw [φ.symm_apply_apply]; simp only [eqRec_eq_cast, cast_cast, cast_eq]
  have hinv_hom : ιInv ≫ TopologicalOver.initialLiftHom U src () = 𝟙 I :=
    U.map_injective <| ConcreteCategory.hom_ext _ _ fun y ↦ by
      rw [Functor.map_comp, types_comp_apply, hInit.map_apply, hιInv,
        CategoryTheory.Functor.map_id, types_id_apply]
      dsimp [src]; simpa only [eqRec_eq_cast, cast_cast, cast_eq] using φ.apply_symm_apply y
  refine ⟨I', eI', ⟨TopologicalOver.initialLiftHom U src (), ιInv, hhom_inv, hinv_hom⟩,
    e ≫ ιInv, by rw [assoc, hinv_hom, comp_id], fun x ↦ ?_⟩
  rw [Functor.map_comp, types_comp_apply, hιInv]
  exact congrArg (fun u ↦ eI'.symm ▸ u) (φ.symm_apply_apply (Quot.mk r x))

private lemma transport_fiber_eq {U : B ⥤ Type u} {X : Type u}
    {a b : { C₀ : B // U.obj C₀ = X }} (h : a = b) (y : U.obj a.1) (z : X)
    (hy : y = a.2.symm ▸ z) : U.map (eqToHom (congrArg Subtype.val h)) y = b.2.symm ▸ z := by
  subst h; simp [hy]

/-- **Characterization of epireflective subcategories in categories topological over `Type u`**:
`P : ObjectProperty B` is epireflective iff closed under `Type u`-products and strong subobjects. -/
theorem isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects
    (U : B ⥤ Type u) [TopologicalOver U] (P : ObjectProperty B) :
    IsEpireflective P ↔
      IsClosedUnderTypeProducts.{u} P ∧ IsClosedUnderStrongSubobjects P := by
  have : Limits.HasLimitsOfSize.{u, u} B := TopologicalOver.hasLimitsOfSize U
  refine ⟨fun hP ↦ ⟨fun J X _ hX ↦ hP.prop_piObj X hX,
    fun A B₀ m _ hB₀ ↦ hP.prop_of_strongMono m hB₀⟩, fun ⟨hprod, hsub⟩ ↦ ?_⟩
  have hIsoClosed := hsub.isClosedUnderIsomorphisms
  refine ⟨hIsoClosed, fun B₀ ↦ ?_⟩
  let RawJ : Type u :=
    Σ (r : U.obj B₀ → U.obj B₀ → Prop), Shrink.{u} { A : B // U.obj A = Quot r }
  let fib (p : RawJ) : { A : B // U.obj A = Quot p.1 } := (equivShrink _).symm p.2
  let J : Type u := { p : RawJ // P (fib p).1 ∧
    ∃ q : B₀ ⟶ (fib p).1, ∀ x : U.obj B₀, U.map q x = (fib p).2.symm ▸ Quot.mk p.1 x }
  let X : J → B := fun j ↦ (fib j.1).1
  let q : ∀ j : J, B₀ ⟶ X j := fun j ↦ j.2.2.choose
  have hq (j : J) (x : U.obj B₀) :
      U.map (q j) x = (fib j.1).2.symm ▸ Quot.mk j.1.1 x := j.2.2.choose_spec x
  obtain ⟨S, u, hepi_u, hu_comp, -⟩ := exists_epi_factor_strongSubobject U (Limits.Pi.lift q)
  refine ⟨(S.1 : B), hsub S.1.arrow S.2 (hprod J X fun j ↦ j.2.1), u, hepi_u, fun A' hA' f ↦ ?_⟩
  have hex : ∃ g : (S.1 : B) ⟶ A', u ≫ g = f := by
    obtain ⟨S', e', hepi_e', he'_comp, -⟩ := exists_epi_factor_strongSubobject U f
    have _ : Epi e' := hepi_e'
    obtain ⟨I', eI', ι, q₀, hq₀_ι, hq₀⟩ := exists_lift_quot_of_epi U e'
    let r₀ : U.obj B₀ → U.obj B₀ → Prop := fun x y ↦ U.map e' x = U.map e' y
    let fib0 : { C₀ : B // U.obj C₀ = Quot r₀ } := ⟨I', eI'⟩
    let p₀ : RawJ := ⟨r₀, equivShrink _ fib0⟩
    have hfib0 : fib p₀ = fib0 := (equivShrink _).symm_apply_apply fib0
    have hX_eq : (fib p₀).1 = I' := congrArg Subtype.val hfib0
    let j₀ : J := ⟨p₀, hX_eq.symm ▸ hIsoClosed.of_iso ι.symm (hsub S'.1.arrow S'.2 hA'),
      ⟨q₀ ≫ eqToHom hX_eq.symm, fun x ↦ by
        rw [Functor.map_comp, types_comp_apply]
        exact transport_fiber_eq hfib0.symm (U.map q₀ x) (Quot.mk r₀ x) (hq₀ x)⟩⟩
    have hqj₀ : q j₀ ≫ eqToHom hX_eq = q₀ :=
      U.map_injective <| ConcreteCategory.hom_ext _ _ fun x ↦ by
        rw [Functor.map_comp, types_comp_apply]
        exact (transport_fiber_eq hfib0 (U.map (q j₀) x) (Quot.mk r₀ x) (hq j₀ x)).trans
          (hq₀ x).symm
    refine ⟨S.1.arrow ≫ Limits.Pi.π X j₀ ≫ eqToHom hX_eq ≫ ι.hom ≫ S'.1.arrow, ?_⟩
    rw [← assoc u S.1.arrow, hu_comp, ← assoc (Limits.Pi.lift q), Limits.Pi.lift_comp_π,
      ← assoc (q j₀) (eqToHom hX_eq), hqj₀, ← assoc q₀ ι.hom, hq₀_ι, he'_comp]
  exact ⟨hex.choose, hex.choose_spec, fun g hg ↦ (cancel_epi u).1 (hg.trans hex.choose_spec.symm)⟩

/-- In any category `B` topological over `Type u`, `epireflectiveHull P` is epireflective. -/
lemma isEpireflective_epireflectiveHull (U : B ⥤ Type u) [TopologicalOver U]
    (P : ObjectProperty B) : IsEpireflective (epireflectiveHull P) := by
  have : Limits.HasLimitsOfSize.{u, u} B := TopologicalOver.hasLimitsOfSize U
  refine (isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects U _).2 ⟨?_, ?_⟩
  · exact fun J X _ hX Q hQ hPQ ↦
      ((isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects U Q).1 hQ).1
        J X (fun j ↦ hX j Q hQ hPQ)
  · exact fun A B₀ m hm hB₀ Q hQ hPQ ↦
      ((isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects U Q).1 hQ).2
        m hm (hB₀ Q hQ hPQ)

/-- **Explicit epireflective hull theorem**: in `B` topological over `Type u`, `A` belongs to
`epireflectiveHull P` iff `A` admits a strong mono into a `Type u`-product of `P`-objects. -/
theorem epireflectiveHull_iff_exists_strongMono_piObj (U : B ⥤ Type u) [TopologicalOver U]
    (P : ObjectProperty B) (A : B) :
    have : Limits.HasLimitsOfSize.{u, u} B := TopologicalOver.hasLimitsOfSize U
    epireflectiveHull P A ↔
      ∃ (J : Type u) (X : J → B) (_ : ∀ j, P (X j)) (m : A ⟶ Limits.piObj X), StrongMono m := by
  have : Limits.HasLimitsOfSize.{u, u} B := TopologicalOver.hasLimitsOfSize U
  let H : ObjectProperty B := fun C₀ ↦
    ∃ (J : Type u) (X : J → B) (_ : ∀ j, P (X j)) (m : C₀ ⟶ Limits.piObj X), StrongMono m
  refine ⟨fun hA ↦ ?_, fun ⟨J, X, hX, m, hm⟩ Q hQ hPQ ↦ ?_⟩
  · have hPH : P ≤ H := fun C₀ hC₀ ↦ ⟨PUnit.{u + 1}, fun _ ↦ C₀, fun _ ↦ hC₀,
      (Limits.productUniqueIso (fun _ : PUnit.{u + 1} ↦ C₀)).inv, inferInstance⟩
    have hH_epi : IsEpireflective H :=
      (isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects U H).2
        ⟨fun I Y _ hY ↦ by
          choose J_ X_ hX_ m_ hm_ using hY
          have : StrongMono (Limits.Pi.map m_) := strongMono_piMap m_ hm_
          exact ⟨Σ i : I, J_ i, fun p ↦ X_ p.1 p.2, fun p ↦ hX_ p.1 p.2,
            Limits.Pi.map m_ ≫ (Limits.piPiIso J_ X_).hom, inferInstance⟩,
         fun C₀ D₀ n hn ⟨J, X, hX, m, hm⟩ ↦ ⟨J, X, hX, n ≫ m, inferInstance⟩⟩
    exact epireflectiveHull_minimal hH_epi hPH A hA
  · have ⟨hQprod, hQsub⟩ :=
      (isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects U Q).1 hQ
    exact hQsub m hm (hQprod J X (fun j ↦ hPQ _ (hX j)))

private lemma strongMono_piLift_iff_isInitialLift_and_injective
    (U : B ⥤ Type u) [TopologicalOver U] {A A₀ : B} {ι : Type u} (f : ι → (A ⟶ A₀))
    [Limits.HasProduct (fun _ : ι ↦ A₀)] :
    StrongMono (Limits.Pi.lift f) ↔
      IsInitialLift U (fun i x ↦ U.map (f i) x) A rfl f ∧
        Function.Injective (fun a i ↦ U.map (f i) a) := by
  let X : ι → B := fun _ ↦ A₀; let m : A ⟶ Limits.piObj X := Limits.Pi.lift f
  let eProd := piObjEquiv U X
  have heProd_map (a : U.obj A) (i : ι) : eProd (U.map m a) i = U.map (f i) a := by
    rw [piObjEquiv_apply, ← types_comp_apply (U.map m) (U.map (Limits.Pi.π X i)),
      ← Functor.map_comp, Limits.Pi.lift_comp_π]
  refine ⟨fun hm ↦ ?_, fun ⟨hInit, hinj⟩ ↦ ?_⟩
  · obtain ⟨hm_init, hm_inj⟩ :=
      (isInitialInjection_iff U m).1 ((TopologicalOver.strongMono_iff_isInitialInjection U m).1 hm)
    refine ⟨(isInitialLift_iff _ _ _ _ _).2 ⟨fun _ _ ↦ rfl, fun Z g ↦ ⟨fun ⟨g₀, hg₀⟩ i ↦
      ⟨g₀ ≫ f i, fun z ↦ by simp [hg₀ z]⟩, fun hh ↦ ?_⟩⟩,
      fun a₁ a₂ ha ↦ hm_inj (eProd.injective (funext fun i ↦ by
        rw [heProd_map, heProd_map]; exact congrFun ha i))⟩
    choose hᵢ hhᵢ using hh
    refine (hm_init.exists_lift g (Limits.Pi.lift hᵢ) fun z ↦ eProd.injective (funext fun i ↦ ?_))
      |>.imp fun g₀ hg₀ ↦ hg₀
    rw [piObjEquiv_apply, ← types_comp_apply (U.map (Limits.Pi.lift hᵢ)) (U.map (Limits.Pi.π X i)),
      ← Functor.map_comp, Limits.Pi.lift_comp_π, hhᵢ i z, heProd_map]
  · refine IsInitialInjection.strongMono U ((isInitialInjection_iff U m).2 ⟨?_, ?_⟩)
    · refine (isInitialMorphism_iff U m).2 fun Z g ↦
        ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ m, fun z ↦ by simp [hg₀ z]⟩, fun ⟨h, hh⟩ ↦ ?_⟩
      refine hInit.exists_lift g fun i ↦ ⟨h ≫ Limits.Pi.π X i, fun z ↦ ?_⟩
      rw [Functor.map_comp, types_comp_apply, hh z, ← types_comp_apply (U.map m),
        ← Functor.map_comp, Limits.Pi.lift_comp_π]
    · exact fun a₁ a₂ ha ↦
        hinj (funext fun i ↦ by dsimp; rw [← heProd_map a₁ i, ← heProd_map a₂ i, ha])

/-- **Initial-source characterization of simple epireflective subcategories**: in `B` topological
over `Type u`, `P` is simple iff epireflective with a cogenerator `A₀` receiving a `Type u`-indexed
point-separating initial source from every `P`-object. -/
theorem isSimple_iff_exists_monoInitialSource (U : B ⥤ Type u) [TopologicalOver U]
    (P : ObjectProperty B) :
    IsSimple P ↔ IsEpireflective P ∧ ∃ A₀ : B, P A₀ ∧ ∀ A : B, P A →
      ∃ (ι : Type u) (f : ι → (A ⟶ A₀)), IsInitialLift U (fun i x ↦ U.map (f i) x) A rfl f ∧
        Function.Injective (fun a i ↦ U.map (f i) a) := by
  have : Limits.HasLimitsOfSize.{u, u} B := TopologicalOver.hasLimitsOfSize U
  refine ⟨fun hP ↦ ⟨hP.isEpireflective, ?_⟩, fun ⟨hP, A₀, hA₀, hsrc⟩ ↦ ⟨hP, A₀, hA₀, ?_⟩⟩
  · obtain ⟨A₀, hA₀, heq⟩ := hP.eq_epireflectiveHull_iso
    refine ⟨A₀, hA₀, fun A hA ↦ ?_⟩
    have hhull : (epireflectiveHull (fun C₀ ↦ Nonempty (C₀ ≅ A₀))) A := by rwa [← heq]
    obtain ⟨ι, X, hX, m, hm⟩ := (epireflectiveHull_iff_exists_strongMono_piObj U _ A).1 hhull
    let m' : A ⟶ Limits.piObj (fun _ : ι ↦ A₀) := m ≫ (Limits.Pi.mapIso fun i ↦ (hX i).some).hom
    have hm' : StrongMono m' := inferInstance
    let f : ι → (A ⟶ A₀) := fun i ↦ m' ≫ Limits.Pi.π (fun _ : ι ↦ A₀) i
    have hf : Limits.Pi.lift f = m' := Limits.Pi.hom_ext _ _ fun i ↦ by simp [f]
    rw [← hf] at hm'
    exact ⟨ι, f, (strongMono_piLift_iff_isInitialLift_and_injective U f).1 hm'⟩
  · intro Q hQ hQA₀ A hA
    obtain ⟨ι, f, hInit, hinj⟩ := hsrc A hA
    have hm : StrongMono (Limits.Pi.lift f) :=
      (strongMono_piLift_iff_isInitialLift_and_injective U f).2 ⟨hInit, hinj⟩
    have ⟨hQprod, hQsub⟩ :=
      (isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects U Q).1 hQ
    exact hQsub (Limits.Pi.lift f) hm (hQprod ι (fun _ ↦ A₀) (fun _ ↦ hQA₀))

/-- If `P` is epireflective, `P A₀`, every `P`-object admits a `Type u`-indexed initial source
into `A₀`, and `U.obj A₀` has distinct points `y₀ ≠ y₁` realizing all `Bool`-maps, `P` is simple. -/
theorem isSimple_of_exists_initialSource_of_indiscretePoints (U : B ⥤ Type u) [TopologicalOver U]
    {P : ObjectProperty B} (hP : IsEpireflective P) {A₀ : B} (hA₀ : P A₀)
    (hsrc : ∀ A : B, P A →
      ∃ (ι : Type u) (f : ι → (A ⟶ A₀)), IsInitialLift U (fun i x ↦ U.map (f i) x) A rfl f)
    (y₀ y₁ : U.obj A₀) (hne : y₀ ≠ y₁) (hind : ∀ (Z : B) (ψ : U.obj Z → Bool),
      ∃ k : Z ⟶ A₀, ∀ z : U.obj Z, U.map k z = cond (ψ z) y₀ y₁) : IsSimple P := by
  refine (isSimple_iff_exists_monoInitialSource U P).2 ⟨hP, A₀, hA₀, fun A hA ↦ ?_⟩
  obtain ⟨ι, f, hInit⟩ := hsrc A hA
  let K : Type u := U.obj A → Bool; let k : K → (A ⟶ A₀) := fun ψ ↦ (hind A ψ).choose
  have hk (ψ : K) (a : U.obj A) : U.map (k ψ) a = cond (ψ a) y₀ y₁ := (hind A ψ).choose_spec a
  let F : ι ⊕ K → (A ⟶ A₀) := Sum.elim f k
  refine ⟨ι ⊕ K, F, (isInitialLift_iff _ _ _ _ _).2 ⟨fun _ _ ↦ rfl, fun Z g ↦
    ⟨fun ⟨g₀, hg₀⟩ j ↦ ⟨g₀ ≫ F j, fun z ↦ by simp [hg₀ z]⟩,
     fun hh ↦ hInit.exists_lift g fun i ↦ hh (Sum.inl i)⟩⟩, fun a₁ a₂ ha ↦ ?_⟩
  classical
  let ψ : K := fun a ↦ decide (a = a₁)
  have hval := congrFun ha (Sum.inr ψ)
  dsimp [F] at hval; rw [hk ψ a₁, hk ψ a₂] at hval; dsimp [ψ] at hval
  rw [decide_eq_true rfl, Bool.cond_true] at hval
  by_contra hne21; rw [decide_eq_false (Ne.symm hne21), Bool.cond_false] at hval; exact hne hval

/-- If `P` is epireflective, `P A₀`, every `P`-object has a `Type u`-indexed initial source into
`A₀`, and `indiscreteObj U (ULift.{u} Bool)` embeds via a monomorphism into `A₀`, `P` is simple. -/
theorem isSimple_of_exists_initialSource_of_indiscretePair (U : B ⥤ Type u) [TopologicalOver U]
    {P : ObjectProperty B} (hP : IsEpireflective P) {A₀ : B} (hA₀ : P A₀)
    (hsrc : ∀ A : B, P A →
      ∃ (ι : Type u) (f : ι → (A ⟶ A₀)), IsInitialLift U (fun i x ↦ U.map (f i) x) A rfl f)
    (d : TopologicalOver.indiscreteObj U (ULift.{u} Bool) ⟶ A₀) [Mono d] : IsSimple P := by
  let e := TopologicalOver.map_indiscreteObj U (ULift.{u} Bool)
  have hne : U.map d (e.symm ▸ ULift.up true) ≠ U.map d (e.symm ▸ ULift.up false) := fun h ↦ by
    have heq := congrArg (fun x ↦ ULift.down (cast e x))
      ((TopologicalOver.mono_iff_injective_map U d).1 inferInstance h)
    dsimp at heq; simp only [eqRec_eq_cast, cast_cast, cast_eq] at heq; exact Bool.noConfusion heq
  refine isSimple_of_exists_initialSource_of_indiscretePoints U hP hA₀ hsrc _ _ hne fun Z ψ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := TopologicalOver.exists_lift_indiscreteObj U (Z := Z)
    (S := ULift.{u} Bool) (fun z ↦ ULift.up (ψ z))
  refine ⟨k₀ ≫ d, fun z ↦ ?_⟩
  rw [Functor.map_comp, types_comp_apply, hk₀ z]; cases ψ z <;> rfl

end TopologicalOverCharacterization

end ObjectProperty

section MarkedSetWitnesses

universe u

namespace MarkedSet

private lemma isIso_mark_eq {A B₀ : MarkedSet.{u}} (e : A ≅ B₀) (x : A.carrier) :
    A.mark x = B₀.mark (e.hom.1 x) := by
  have h₂ := e.inv.2 (e.hom.1 x)
  have hinv : e.inv.1 (e.hom.1 x) = x :=
    ConcreteCategory.congr_hom (congrArg forgetFunctor.map e.hom_inv_id) x
  rw [hinv] at h₂
  exact le_antisymm (e.hom.2 x) h₂

private lemma strongMono_mark_eq {A B₀ : MarkedSet.{u}} (m : A ⟶ B₀) [StrongMono m]
    (x : A.carrier) : A.mark x = B₀.mark (m.1 x) := by
  have hm_init : IsInitialMorphism forgetFunctor m :=
    ((isInitialInjection_iff forgetFunctor m).1
      ((TopologicalOver.strongMono_iff_isInitialInjection forgetFunctor m).1 inferInstance)).1
  cases hmx : A.mark x
  · cases hmy : B₀.mark (m.1 x)
    · rfl
    · let Z : MarkedSet.{u} := ⟨PUnit.{u + 1}, fun _ ↦ true⟩
      obtain ⟨g₀, hg₀⟩ := hm_init.exists_lift (Z := Z) (fun _ ↦ x)
        ⟨fun _ ↦ m.1 x, fun _ ↦ by simpa [Z] using hmy.symm.le⟩ fun _ ↦ rfl
      have hle := g₀.2 PUnit.unit; have hg₀' : g₀.1 PUnit.unit = x := hg₀ PUnit.unit
      rw [hg₀', hmx] at hle; exact absurd hle (by decide)
  · exact (Bool.eq_true_of_true_le (hmx ▸ m.2 x)).symm

private lemma strongMono_injective {A B₀ : MarkedSet.{u}} (m : A ⟶ B₀) [StrongMono m] :
    Function.Injective m.1 :=
  (TopologicalOver.mono_iff_injective_map forgetFunctor m).1 inferInstance

private noncomputable def markedPiEquiv {J : Type u} (X : J → MarkedSet.{u}) [Limits.HasProduct X] :
    (Limits.piObj X).carrier ≃ (∀ j : J, (X j).carrier) := piObjEquiv forgetFunctor.{u} X

private lemma markedPiEquiv_apply {J : Type u} (X : J → MarkedSet.{u}) [Limits.HasProduct X]
    (p : (Limits.piObj X).carrier) (j : J) : markedPiEquiv X p j = (Limits.Pi.π X j).1 p :=
  piObjEquiv_apply forgetFunctor.{u} X p j

private lemma piObj_mark_eq_true_iff {J : Type u} (X : J → MarkedSet.{u}) [Limits.HasProduct X]
    (p : (Limits.piObj X).carrier) :
    (Limits.piObj X).mark p = true ↔ ∀ j : J, (X j).mark ((Limits.Pi.π X j).1 p) = true := by
  refine ⟨fun hp j ↦ Bool.eq_true_of_true_le (hp ▸ (Limits.Pi.π X j).2 p), fun hforall ↦ ?_⟩
  let src : ∀ j : J, (Limits.piObj X).carrier → forgetFunctor.obj (X j) :=
    fun j x ↦ (Limits.Pi.π X j).1 x
  let P' : MarkedSet.{u} := sourceLiftObj src
  let k : P' ⟶ Limits.piObj X := Limits.Pi.lift fun j ↦ sourceLiftHom src j
  have hk : k.1 = id := funext fun x ↦ by
    let x₀ : (Limits.piObj X).carrier := x; change k.1 x = x₀
    refine (markedPiEquiv X).injective (funext fun j ↦ ?_)
    rw [markedPiEquiv_apply, markedPiEquiv_apply]
    exact ConcreteCategory.congr_hom
      (congrArg forgetFunctor.map (Limits.Pi.lift_comp_π (fun j ↦ sourceLiftHom src j) j)) x
  have hle := k.2 p
  rw [(sourceLiftObj_mark_eq_true_iff src p).2 hforall, hk] at hle
  exact Bool.eq_true_of_true_le hle

private lemma piObj_mark_eq_false {J : Type u} {X : J → MarkedSet.{u}} [Limits.HasProduct X]
    {j₀ : J} (hfalse : ∀ x : (X j₀).carrier, (X j₀).mark x = false)
    (p : (Limits.piObj X).carrier) : (Limits.piObj X).mark p = false := by
  cases hmp : (Limits.piObj X).mark p
  · rfl
  · exact absurd (((piObj_mark_eq_true_iff X p).1 hmp j₀).symm.trans (hfalse _)) (by decide)

private lemma nontrivial_markedSet : Nontrivial MarkedSet.{u} :=
  ⟨⟨⟨ULift.{u} ℕ, fun _ ↦ false⟩, ⟨ULift.{u} ℕ, fun _ ↦ true⟩, fun h ↦ by
    injection h with _ hm; exact Bool.noConfusion (congrFun hm (ULift.up 0))⟩⟩

/-- Object property selecting marked sets where every element is marked `true`. -/
def allTrue : ObjectProperty MarkedSet.{u} := fun A ↦ ∀ x : A.carrier, A.mark x = true

/-- Unfolding characterization of `MarkedSet.allTrue`. -/
lemma allTrue_def : allTrue.{u} = fun A ↦ ∀ x : A.carrier, A.mark x = true := by rfl

/-- Evaluating `MarkedSet.allTrue` on `A`. -/
@[simp, grind =]
lemma allTrue_apply (A : MarkedSet.{u}) : allTrue A ↔ ∀ x : A.carrier, A.mark x = true := by rfl

/-- `MarkedSet.allTrue` is epireflective in `MarkedSet.{u}`. -/
lemma isEpireflective_allTrue : ObjectProperty.IsEpireflective (allTrue.{u}) := by
  refine ⟨⟨fun e h x ↦ (isIso_mark_eq e.symm x).trans (h (e.inv.1 x))⟩, fun B₀ ↦ ?_⟩
  let A : MarkedSet.{u} := ⟨B₀.carrier, fun _ ↦ true⟩
  let u : B₀ ⟶ A := ⟨id, fun _ ↦ Bool.le_true _⟩
  refine ⟨A, fun _ ↦ rfl, u,
    (TopologicalOver.epi_iff_surjective_map forgetFunctor u).2 Function.surjective_id,
    fun A' hA' f ↦ ⟨⟨f.1, fun x ↦ by simp [A, hA' (f.1 x)]⟩, rfl, fun g hg ↦
      forgetFunctor.map_injective <| ConcreteCategory.hom_ext _ _ fun x ↦
        ConcreteCategory.congr_hom (congrArg forgetFunctor.map hg) x⟩⟩

/-- `MarkedSet.allTrue` is a simple epireflective subcategory of `MarkedSet.{u}`. -/
lemma isSimple_allTrue : ObjectProperty.IsSimple (allTrue.{u}) := by
  let A₀ : MarkedSet.{u} := TopologicalOver.indiscreteObj forgetFunctor.{u} (ULift.{u} Bool)
  have hA₀ : allTrue A₀ := fun x ↦ by
    let x' : forgetFunctor.obj A₀ := x
    obtain ⟨k, hk⟩ := TopologicalOver.exists_lift_indiscreteObj forgetFunctor.{u}
      (Z := ⟨PUnit.{u + 1}, fun _ ↦ true⟩) (S := ULift.{u} Bool)
      (fun _ ↦ cast (TopologicalOver.map_indiscreteObj forgetFunctor.{u} (ULift.{u} Bool)) x')
    have hle := k.2 PUnit.unit
    have hk' : k.1 PUnit.unit = x := by
      have h : forgetFunctor.map k PUnit.unit = x' := by
        simpa only [eqRec_eq_cast, cast_cast, cast_eq] using hk PUnit.unit
      exact h
    rw [hk'] at hle; exact Bool.eq_true_of_true_le hle
  refine ObjectProperty.isSimple_of_exists_initialSource_of_indiscretePair forgetFunctor.{u}
    isEpireflective_allTrue hA₀ (fun A hA ↦ ?_) (𝟙 A₀)
  refine ⟨PEmpty.{u + 1}, PEmpty.elim, (isInitialLift_iff _ _ _ _ _).2 ⟨fun i ↦ i.elim,
    fun Z g ↦ ⟨fun _ i ↦ i.elim, fun _ ↦ ⟨⟨g, fun z ↦ by simp [hA (g z)]⟩, fun _ ↦ rfl⟩⟩⟩⟩

/-- The top object property `⊤ : ObjectProperty MarkedSet.{u}` is epireflective. -/
lemma isEpireflective_top :
    ObjectProperty.IsEpireflective (⊤ : ObjectProperty MarkedSet.{u}) :=
  ⟨⟨fun _ _ ↦ trivial⟩, fun B₀ ↦ ⟨B₀, trivial, 𝟙 B₀, inferInstance, fun _ _ f ↦
    ⟨f, id_comp f, fun _ hg ↦ (id_comp _).symm.trans hg⟩⟩⟩

/-- The top object property `⊤ : ObjectProperty MarkedSet.{u}` is simple. -/
lemma isSimple_top : ObjectProperty.IsSimple (⊤ : ObjectProperty MarkedSet.{u}) := by
  let A₀ : MarkedSet.{u} := ⟨ULift.{u} (Fin 3), fun i ↦ decide (i.down ≠ 0)⟩
  let indBool := TopologicalOver.indiscreteObj forgetFunctor.{u} (ULift.{u} Bool)
  let e := TopologicalOver.map_indiscreteObj forgetFunctor.{u} (ULift.{u} Bool)
  let dFun : forgetFunctor.obj indBool → A₀.carrier := fun x ↦
    ULift.up (if (cast e x).down then (1 : Fin 3) else 2)
  let d : indBool ⟶ A₀ := ⟨dFun, fun x ↦ by
    have hm : A₀.mark (dFun x) = true := by dsimp [A₀, dFun]; split_ifs <;> decide
    exact hm ▸ Bool.le_true _⟩
  have hd_mono : Mono d :=
    (TopologicalOver.mono_iff_injective_map forgetFunctor.{u} d).2 fun x₁ x₂ hx ↦ by
      have hx' := congrArg ULift.down hx; change (dFun x₁).down = (dFun x₂).down at hx'
      dsimp [dFun] at hx'
      have hbool : (cast e x₁).down = (cast e x₂).down := by
        cases h₁ : (cast e x₁).down <;> cases h₂ : (cast e x₂).down <;> simp_all
      have hval' := congrArg (cast e.symm) (congrArg ULift.up hbool)
      change cast e.symm (cast e x₁) = cast e.symm (cast e x₂) at hval'
      simpa only [cast_cast, cast_eq] using hval'
  refine ObjectProperty.isSimple_of_exists_initialSource_of_indiscretePair forgetFunctor.{u}
    isEpireflective_top trivial (fun A _ ↦ ?_) d
  let f₀ : A ⟶ A₀ := ⟨fun a ↦ ULift.up (if A.mark a then (1 : Fin 3) else 0),
    fun a ↦ by cases hma : A.mark a <;> simp [A₀, hma]⟩
  refine ⟨PUnit.{u + 1}, fun _ ↦ f₀, (isInitialLift_iff _ _ _ _ _).2 ⟨fun _ _ ↦ rfl, fun Z g ↦
    ⟨fun ⟨g₀, hg₀⟩ _ ↦ ⟨g₀ ≫ f₀, fun z ↦ by simp [hg₀ z]⟩, fun hh ↦ ?_⟩⟩⟩
  obtain ⟨h, hh⟩ := hh PUnit.unit
  refine ⟨⟨g, fun z ↦ ?_⟩, fun _ ↦ rfl⟩
  cases hmz : Z.mark z
  · exact Bool.false_le _
  · have hle := h.2 z; have hhz : h.1 z = f₀.1 (g z) := hh z; rw [hmz, hhz] at hle
    have hmark := Bool.eq_true_of_true_le hle
    dsimp [f₀, A₀] at hmark; cases hga : A.mark (g z) <;> simp_all

/-- Object property selecting marked sets whose marking is constant. -/
def homogeneousMark : ObjectProperty MarkedSet.{u} :=
  fun A ↦ (∀ x : A.carrier, A.mark x = true) ∨ (∀ x : A.carrier, A.mark x = false)

/-- Unfolding characterization of `MarkedSet.homogeneousMark`. -/
lemma homogeneousMark_def : homogeneousMark.{u} =
    fun A ↦ (∀ x : A.carrier, A.mark x = true) ∨ (∀ x : A.carrier, A.mark x = false) := by rfl

/-- Evaluating `MarkedSet.homogeneousMark` on `A`. -/
@[simp, grind =]
lemma homogeneousMark_apply (A : MarkedSet.{u}) : homogeneousMark A ↔
    (∀ x : A.carrier, A.mark x = true) ∨ (∀ x : A.carrier, A.mark x = false) := by rfl

/-- `MarkedSet.homogeneousMark` is epireflective in `MarkedSet.{u}`. -/
lemma isEpireflective_homogeneousMark :
    ObjectProperty.IsEpireflective (homogeneousMark.{u}) := by
  have : Limits.HasLimitsOfSize.{u, u} MarkedSet.{u} :=
    TopologicalOver.hasLimitsOfSize forgetFunctor.{u}
  refine (ObjectProperty.isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects
    forgetFunctor.{u} homogeneousMark).2 ⟨fun J X _ hX ↦ ?_, fun _ _ m _ hB₀ ↦ ?_⟩
  · by_cases hall : ∀ j : J, ∀ x : (X j).carrier, (X j).mark x = true
    · exact Or.inl fun p ↦ (piObj_mark_eq_true_iff X p).2 fun j ↦ hall j _
    · obtain ⟨j₀, hj₀⟩ := not_forall.1 hall
      exact Or.inr (piObj_mark_eq_false ((hX j₀).resolve_left hj₀))
  · exact hB₀.elim (fun ht ↦ Or.inl fun x ↦ (strongMono_mark_eq m x).trans (ht (m.1 x)))
      (fun hf ↦ Or.inr fun x ↦ (strongMono_mark_eq m x).trans (hf (m.1 x)))

/-- `MarkedSet.homogeneousMark` is epireflective in `MarkedSet.{u}` yet not simple. -/
lemma not_isSimple_homogeneousMark : ¬ ObjectProperty.IsSimple (homogeneousMark.{u}) := by
  have : Limits.HasLimitsOfSize.{u, u} MarkedSet.{u} :=
    TopologicalOver.hasLimitsOfSize forgetFunctor.{u}
  rintro ⟨_, A₀, hA₀, hmin⟩
  rcases hA₀ with ht | hf
  · exact Bool.noConfusion (hmin allTrue isEpireflective_allTrue ht
      ⟨PUnit.{u + 1}, fun _ ↦ false⟩ (Or.inr fun _ ↦ rfl) PUnit.unit)
  · let Q : ObjectProperty MarkedSet.{u} :=
      fun A ↦ (∀ x : A.carrier, A.mark x = false) ∨ Subsingleton A.carrier
    have hQ : ObjectProperty.IsEpireflective Q :=
      (ObjectProperty.isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects
        forgetFunctor.{u} Q).2 ⟨fun J X _ hX ↦ by
          by_cases hsub : ∀ j : J, Subsingleton (X j).carrier
          · exact Or.inr ⟨fun p₁ p₂ ↦
              (markedPiEquiv X).injective (funext fun j ↦ (hsub j).elim _ _)⟩
          · obtain ⟨j₀, hj₀⟩ := not_forall.1 hsub
            exact Or.inl (piObj_mark_eq_false ((hX j₀).resolve_right hj₀)),
        fun _ _ m _ hB₀ ↦ hB₀.elim
          (fun hfB ↦ Or.inl fun x ↦ (strongMono_mark_eq m x).trans (hfB (m.1 x)))
          (fun hsubB ↦ Or.inr ⟨fun x₁ x₂ ↦ strongMono_injective m (hsubB.elim _ _)⟩)⟩
    rcases hmin Q hQ (Or.inl hf) ⟨ULift.{u} Bool, fun _ ↦ true⟩ (Or.inl fun _ ↦ rfl) with
      hfB | hsubB
    · exact Bool.noConfusion (hfB (ULift.up true))
    · exact Bool.noConfusion (congrArg ULift.down (hsubB.elim (ULift.up true) (ULift.up false)))

/-- Object property selecting marked sets having at least one `true`-marked element. -/
def existsTrue : ObjectProperty MarkedSet.{u} := fun A ↦ ∃ x : A.carrier, A.mark x = true

/-- Unfolding characterization of `MarkedSet.existsTrue`. -/
lemma existsTrue_def : existsTrue.{u} = fun A ↦ ∃ x : A.carrier, A.mark x = true := by rfl

/-- Evaluating `MarkedSet.existsTrue` on `A`. -/
@[simp, grind =]
lemma existsTrue_apply (A : MarkedSet.{u}) :
    existsTrue A ↔ ∃ x : A.carrier, A.mark x = true := by rfl

/-- `MarkedSet.existsTrue` is closed under `Type u`-indexed products. -/
lemma isClosedUnderTypeProducts_existsTrue :
    ObjectProperty.IsClosedUnderTypeProducts.{u} (existsTrue.{u}) := by
  intro J X _ hX; choose x hx using hX; let eProd := markedPiEquiv X
  refine ⟨eProd.symm x, (piObj_mark_eq_true_iff X (eProd.symm x)).2 fun j ↦ ?_⟩
  rw [← markedPiEquiv_apply, eProd.apply_symm_apply]; exact hx j

/-- `MarkedSet.existsTrue` is not closed under strong subobjects. -/
lemma not_isClosedUnderStrongSubobjects_existsTrue :
    ¬ ObjectProperty.IsClosedUnderStrongSubobjects (existsTrue.{u}) := by
  intro hsub
  let A : MarkedSet.{u} := ⟨PUnit.{u + 1}, fun _ ↦ false⟩
  let B₀ : MarkedSet.{u} := ⟨ULift.{u} Bool, fun b ↦ b.down⟩
  let m : A ⟶ B₀ := ⟨fun _ ↦ ULift.up false, fun _ ↦ le_rfl⟩
  have hm_init : IsInitialMorphism forgetFunctor.{u} m :=
    (isInitialMorphism_iff forgetFunctor.{u} m).2 fun Z g ↦
      ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ m, fun z ↦ by simp [hg₀ z]⟩, fun ⟨h, hh⟩ ↦ ⟨⟨g, fun z ↦ by
        cases hmz : Z.mark z
        · exact Bool.false_le _
        · have hle := h.2 z; have hhz : h.1 z = m.1 (g z) := hh z
          rw [hmz, hhz] at hle; dsimp [B₀, m] at hle; exact absurd hle (by decide)⟩, fun _ ↦ rfl⟩⟩
  have hm : StrongMono m :=
    IsInitialInjection.strongMono forgetFunctor.{u}
      ((isInitialInjection_iff forgetFunctor.{u} m).2 ⟨hm_init, fun _ _ _ ↦ rfl⟩)
  exact Bool.noConfusion (hsub m hm ⟨ULift.up true, rfl⟩).choose_spec

/-- `MarkedSet.existsTrue` is not epireflective in `MarkedSet.{u}`. -/
lemma not_isEpireflective_existsTrue : ¬ ObjectProperty.IsEpireflective (existsTrue.{u}) :=
  fun h ↦ not_isClosedUnderStrongSubobjects_existsTrue
    ((ObjectProperty.isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects
      forgetFunctor.{u} existsTrue).1 h).2

/-- Object property selecting marked sets having at most one `false`-marked element. -/
def atMostOneFalse : ObjectProperty MarkedSet.{u} :=
  fun A ↦ Subsingleton { x : A.carrier // A.mark x = false }

/-- Unfolding characterization of `MarkedSet.atMostOneFalse`. -/
lemma atMostOneFalse_def :
    atMostOneFalse.{u} = fun A ↦ Subsingleton { x : A.carrier // A.mark x = false } := by rfl

/-- Evaluating `MarkedSet.atMostOneFalse` on `A`. -/
@[simp, grind =]
lemma atMostOneFalse_apply (A : MarkedSet.{u}) :
    atMostOneFalse A ↔ Subsingleton { x : A.carrier // A.mark x = false } := by rfl

/-- `MarkedSet.atMostOneFalse` is closed under strong subobjects. -/
lemma isClosedUnderStrongSubobjects_atMostOneFalse :
    ObjectProperty.IsClosedUnderStrongSubobjects (atMostOneFalse.{u}) := fun _ _ m _ hB₀ ↦
  ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ Subtype.ext <| strongMono_injective m <| congrArg Subtype.val
    (hB₀.elim ⟨m.1 x₁, (strongMono_mark_eq m x₁).symm.trans hx₁⟩
      ⟨m.1 x₂, (strongMono_mark_eq m x₂).symm.trans hx₂⟩)⟩

/-- `MarkedSet.atMostOneFalse` is not closed under `Type u`-indexed products. -/
lemma not_isClosedUnderTypeProducts_atMostOneFalse :
    ¬ ObjectProperty.IsClosedUnderTypeProducts.{u} (atMostOneFalse.{u}) := by
  have : Limits.HasLimitsOfSize.{u, u} MarkedSet.{u} :=
    TopologicalOver.hasLimitsOfSize forgetFunctor.{u}
  intro hprod
  let B₀ : MarkedSet.{u} := ⟨ULift.{u} Bool, fun b ↦ b.down⟩
  have hB₀ : atMostOneFalse B₀ := ⟨fun ⟨⟨b₁⟩, h₁⟩ ⟨⟨b₂⟩, h₂⟩ ↦ by
    cases b₁ <;> cases b₂ <;> dsimp [B₀] at h₁ h₂ <;> simp_all⟩
  let X : ULift.{u} Bool → MarkedSet.{u} := fun _ ↦ B₀
  have hpi := hprod (ULift.{u} Bool) X (fun _ ↦ hB₀); let eProd := markedPiEquiv X
  have hfalse (j₀ : ULift.{u} Bool) (f : ULift.{u} Bool → B₀.carrier) (hf : f j₀ = ULift.up false) :
      (Limits.piObj X).mark (eProd.symm f) = false := by
    cases hm : (Limits.piObj X).mark (eProd.symm f)
    · rfl
    · have h := (piObj_mark_eq_true_iff X (eProd.symm f)).1 hm j₀
      rw [← markedPiEquiv_apply, eProd.apply_symm_apply, hf] at h
      dsimp [X, B₀] at h; exact absurd h (by decide)
  let f₁ : ULift.{u} Bool → B₀.carrier := fun b ↦ ULift.up b.down
  let f₂ : ULift.{u} Bool → B₀.carrier := fun b ↦ ULift.up (!b.down)
  have hval := congrArg (fun p ↦ (eProd p (ULift.up true)).down) (congrArg Subtype.val
    (hpi.elim ⟨eProd.symm f₁, hfalse (ULift.up false) f₁ rfl⟩
      ⟨eProd.symm f₂, hfalse (ULift.up true) f₂ rfl⟩))
  dsimp at hval; rw [eProd.apply_symm_apply, eProd.apply_symm_apply] at hval
  exact Bool.noConfusion hval

/-- `MarkedSet.atMostOneFalse` is not epireflective in `MarkedSet.{u}`. -/
lemma not_isEpireflective_atMostOneFalse : ¬ ObjectProperty.IsEpireflective (atMostOneFalse.{u}) :=
  fun h ↦ not_isClosedUnderTypeProducts_atMostOneFalse
    ((ObjectProperty.isEpireflective_iff_closedUnderTypeProducts_and_strongSubobjects
      forgetFunctor.{u} atMostOneFalse).1 h).1

end MarkedSet

/-- Positive non-vacuity witness for `ObjectProperty.IsEpireflective` in `MarkedSet.{u}`. -/
lemma exists_isEpireflective_nontrivial :
    ∃ (B : Type (u + 1)) (_ : LargeCategory B) (_ : Nontrivial B) (P : ObjectProperty B),
      P ≠ ⊤ ∧ P ≠ ⊥ ∧ ObjectProperty.IsEpireflective P :=
  ⟨MarkedSet.{u}, inferInstance, MarkedSet.nontrivial_markedSet, MarkedSet.allTrue.{u},
    fun h ↦ Bool.noConfusion ((congrFun h ⟨PUnit.{u + 1}, fun _ ↦ false⟩).mpr trivial PUnit.unit),
    fun h ↦ (congrFun h ⟨PUnit.{u + 1}, fun _ ↦ true⟩).mp (fun _ ↦ rfl),
    MarkedSet.isEpireflective_allTrue⟩

/-- Negative non-tautology witness for `ObjectProperty.IsEpireflective` in `MarkedSet.{u}`. -/
lemma exists_not_isEpireflective_nontrivial :
    ∃ (B : Type (u + 1)) (_ : LargeCategory B) (_ : Nontrivial B) (P : ObjectProperty B),
      P.Nonempty ∧ P.IsClosedUnderIsomorphisms ∧ ¬ ObjectProperty.IsEpireflective P :=
  ⟨MarkedSet.{u}, inferInstance, MarkedSet.nontrivial_markedSet, MarkedSet.existsTrue.{u},
    ⟨⟨PUnit.{u + 1}, fun _ ↦ true⟩, PUnit.unit, rfl⟩,
    ⟨fun e ⟨x, hx⟩ ↦ ⟨e.hom.1 x, Bool.eq_true_of_true_le (hx ▸ e.hom.2 x)⟩⟩,
    MarkedSet.not_isEpireflective_existsTrue⟩

/-- Positive non-vacuity witness for `ObjectProperty.IsSimple` in `MarkedSet.{u}`. -/
lemma exists_isSimple_nontrivial :
    ∃ (B : Type (u + 1)) (_ : LargeCategory B) (_ : Nontrivial B) (P : ObjectProperty B),
      P ≠ ⊤ ∧ P ≠ ⊥ ∧ ObjectProperty.IsSimple P :=
  ⟨MarkedSet.{u}, inferInstance, MarkedSet.nontrivial_markedSet, MarkedSet.allTrue.{u},
    fun h ↦ Bool.noConfusion ((congrFun h ⟨PUnit.{u + 1}, fun _ ↦ false⟩).mpr trivial PUnit.unit),
    fun h ↦ (congrFun h ⟨PUnit.{u + 1}, fun _ ↦ true⟩).mp (fun _ ↦ rfl),
    MarkedSet.isSimple_allTrue⟩

/-- Negative witness showing an epireflective subcategory need not be simple in `MarkedSet.{u}`. -/
lemma exists_isEpireflective_not_isSimple_nontrivial :
    ∃ (B : Type (u + 1)) (_ : LargeCategory B) (_ : Nontrivial B) (P : ObjectProperty B),
      ObjectProperty.IsEpireflective P ∧ ¬ ObjectProperty.IsSimple P :=
  ⟨MarkedSet.{u}, inferInstance, MarkedSet.nontrivial_markedSet, MarkedSet.homogeneousMark.{u},
    MarkedSet.isEpireflective_homogeneousMark, MarkedSet.not_isSimple_homogeneousMark⟩

end MarkedSetWitnesses

end PaperLib.CategoryTheory
