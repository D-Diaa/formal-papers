module

public import Mathlib.CategoryTheory.Types.Basic

/-!
# Initial Lifts of Structured Sources and Initial Morphisms

This module formalizes initial lifts of structured sources, final lifts of structured sinks,
compatible cocone targets, initial morphisms, and initial injections along a forgetful functor
`U : B ⥤ Type u` (following Wyler and Adámek–Herrlich–Strecker, *Abstract and Concrete Categories*).
It proves canonical uniqueness of initial lifts up to unique isomorphism over the base set,
establishes closure, left-cancellation, monomorphicity, and range-inclusion factorization of
initial injections, and provides dual lifting APIs for final sink lifts and compatible cocone
targets. Concrete instances and non-vacuity / non-tautology witnesses are developed in
`PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.TopologicalOver`.

## Main declarations

- `PaperLib.CategoryTheory.IsInitialLift`, `PaperLib.CategoryTheory.IsInitialLift.lift`,
  `PaperLib.CategoryTheory.IsInitialLift.isoOfIsInitialLift`: initial lifts of `U`-structured
  sources and canonical uniqueness up to isomorphism.
- `PaperLib.CategoryTheory.IsInitialMorphism`, `PaperLib.CategoryTheory.IsInitialInjection`:
  `U`-initial morphisms and `U`-initial injections, together with singleton-source
  characterization, composition, left-cancellation, monomorphicity, and range-inclusion
  factorization.
- `PaperLib.CategoryTheory.IsFinalSinkLift`, `PaperLib.CategoryTheory.IsFinalSinkLift.lift`,
  `PaperLib.CategoryTheory.SinkCoconeTarget`,
  `PaperLib.CategoryTheory.SinkCoconeTarget.IsCompatible`: final lifts of `U`-structured sinks,
  induced cocone lifts, and compatible sink cocone targets.
-/

public section

section InitialLifts

open CategoryTheory Category

namespace PaperLib.CategoryTheory

/- Universe variables `w`, `v`, `u`, `u'` represent the indexing sort universe `w`, the morphism
universe `v` and object universe `u'` of the category `B`, and the target universe `u` of the
forgetful functor `U : B ⥤ Type u`. -/
universe w v u u'

variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)

/-- Given a functor `U : B ⥤ Type u`, an indexing family `ι : Sort w`, a set `X : Type u`, a family
of objects `Y : ι → B`, and a `U`-structured source `f : ∀ i : ι, X → U.obj (Y i)`, a triple
`(X₀, e, f₀)` consisting of `X₀ : B`, `e : U.obj X₀ = X`, and `f₀ : ∀ i : ι, X₀ ⟶ Y i` is an
*initial lift* of `f` if:
1. for every `i : ι` and `x : U.obj X₀`, `U.map (f₀ i) x = f i (e ▸ x)`, and
2. for every object `Z : B` and map `g : U.obj Z → U.obj X₀`, `g` lifts to a morphism `g₀ : Z ⟶ X₀`
   in `B` (`∀ z, U.map g₀ z = g z`) if and only if for every `i : ι` the composite
   `U.map (f₀ i) ∘ g` lifts to a morphism `hᵢ : Z ⟶ Y i` in `B`
   (`∀ z, U.map hᵢ z = U.map (f₀ i) (g z)`). -/
def IsInitialLift {ι : Sort w} {X : Type u} {Y : ι → B}
    (f : ∀ i : ι, X → U.obj (Y i)) (X₀ : B) (e : U.obj X₀ = X) (f₀ : ∀ i : ι, X₀ ⟶ Y i) : Prop :=
  (∀ (i : ι) (x : U.obj X₀), U.map (f₀ i) x = f i (e ▸ x)) ∧
    ∀ ⦃Z : B⦄ (g : U.obj Z → U.obj X₀),
      (∃ g₀ : Z ⟶ X₀, ∀ z : U.obj Z, U.map g₀ z = g z) ↔
        ∀ i : ι, ∃ h : Z ⟶ Y i, ∀ z : U.obj Z, U.map h z = U.map (f₀ i) (g z)

/-- Unfolding characterization of `PaperLib.CategoryTheory.IsInitialLift`. -/
@[grind =]
lemma isInitialLift_iff {ι : Sort w} {X : Type u} {Y : ι → B}
    (f : ∀ i : ι, X → U.obj (Y i)) (X₀ : B) (e : U.obj X₀ = X) (f₀ : ∀ i : ι, X₀ ⟶ Y i) :
    IsInitialLift U f X₀ e f₀ ↔
      (∀ (i : ι) (x : U.obj X₀), U.map (f₀ i) x = f i (e ▸ x)) ∧
        ∀ ⦃Z : B⦄ (g : U.obj Z → U.obj X₀),
          (∃ g₀ : Z ⟶ X₀, ∀ z : U.obj Z, U.map g₀ z = g z) ↔
            ∀ i : ι, ∃ h : Z ⟶ Y i, ∀ z : U.obj Z, U.map h z = U.map (f₀ i) (g z) :=
  Iff.rfl

private lemma map_injective_ext [U.Faithful] {X Y : B} {f g : X ⟶ Y}
    (h : ∀ x : U.obj X, U.map f x = U.map g x) : f = g :=
  U.map_injective (ConcreteCategory.hom_ext _ _ h)

private lemma eqRec_symm_apply {α β : Type u} (e : α = β) (y : β) :
    (e ▸ (e.symm ▸ y : α) : β) = y := by
  cases e
  rfl

private lemma symm_eqRec_apply {α β : Type u} (e : α = β) (x : α) :
    (e.symm ▸ (e ▸ x : β) : α) = x := by
  cases e
  rfl

namespace IsInitialLift

variable {U} {ι : Sort w} {X : Type u} {Y : ι → B} {f : ∀ i : ι, X → U.obj (Y i)}
  {X₀ : B} {e : U.obj X₀ = X} {f₀ : ∀ i : ι, X₀ ⟶ Y i}

/-- Evaluating `U.map (f₀ i)` at `x : U.obj X₀` agrees with `f i (e ▸ x)`. -/
lemma map_apply (h : IsInitialLift U f X₀ e f₀) (i : ι) (x : U.obj X₀) :
    U.map (f₀ i) x = f i (e ▸ x) :=
  h.1 i x

/-- Equivalence characterizing when a function `g : U.obj Z → U.obj X₀` lifts to a morphism
`Z ⟶ X₀` in `B`. -/
lemma exists_lift_iff (h : IsInitialLift U f X₀ e f₀) {Z : B} (g : U.obj Z → U.obj X₀) :
    (∃ g₀ : Z ⟶ X₀, ∀ z : U.obj Z, U.map g₀ z = g z) ↔
      ∀ i : ι, ∃ hᵢ : Z ⟶ Y i, ∀ z : U.obj Z, U.map hᵢ z = U.map (f₀ i) (g z) :=
  h.2 g

/-- Existence of a lifted morphism `Z ⟶ X₀` for a map `g : U.obj Z → U.obj X₀` whose composites
with `f₀ i` lift to `Z ⟶ Y i`. -/
lemma exists_lift (h : IsInitialLift U f X₀ e f₀) {Z : B} (g : U.obj Z → U.obj X₀)
    (hg : ∀ i : ι, ∃ hᵢ : Z ⟶ Y i, ∀ z : U.obj Z, U.map hᵢ z = U.map (f₀ i) (g z)) :
    ∃ g₀ : Z ⟶ X₀, ∀ z : U.obj Z, U.map g₀ z = g z :=
  (h.2 g).2 hg

/-- Noncomputably extract the lifted morphism `Z ⟶ X₀` for a map `g : U.obj Z → U.obj X₀` whose
composites with `f₀ i` lift to `Z ⟶ Y i`. -/
noncomputable def lift (h : IsInitialLift U f X₀ e f₀) {Z : B} (g : U.obj Z → U.obj X₀)
    (hg : ∀ i : ι, ∃ hᵢ : Z ⟶ Y i, ∀ z : U.obj Z, U.map hᵢ z = U.map (f₀ i) (g z)) : Z ⟶ X₀ :=
  (h.exists_lift g hg).choose

/-- Unfolding equation for `PaperLib.CategoryTheory.IsInitialLift.lift`. -/
lemma lift_def (h : IsInitialLift U f X₀ e f₀) {Z : B} (g : U.obj Z → U.obj X₀)
    (hg : ∀ i : ι, ∃ hᵢ : Z ⟶ Y i, ∀ z : U.obj Z, U.map hᵢ z = U.map (f₀ i) (g z)) :
    h.lift g hg = (h.exists_lift g hg).choose := by
  rfl

/-- Evaluating `U.map (h.lift g hg)` at `z : U.obj Z` recovers `g z`. -/
@[simp, grind =]
lemma map_lift_apply (h : IsInitialLift U f X₀ e f₀) {Z : B} (g : U.obj Z → U.obj X₀)
    (hg : ∀ i : ι, ∃ hᵢ : Z ⟶ Y i, ∀ z : U.obj Z, U.map hᵢ z = U.map (f₀ i) (g z))
    (z : U.obj Z) : U.map (h.lift g hg) z = g z :=
  (h.exists_lift g hg).choose_spec z

/-- Postcomposing `h.lift` with each source leg `f₀ i` recovers the given morphism `hᵢ i` when
`U` is faithful. -/
@[reassoc]
lemma lift_comp [U.Faithful] (h : IsInitialLift U f X₀ e f₀) {Z : B} (g : U.obj Z → U.obj X₀)
    (hᵢ : ∀ i : ι, Z ⟶ Y i) (hh : ∀ (i : ι) (z : U.obj Z), U.map (hᵢ i) z = U.map (f₀ i) (g z))
    (i : ι) : h.lift g (fun j ↦ ⟨hᵢ j, hh j⟩) ≫ f₀ i = hᵢ i := by
  refine map_injective_ext U fun z ↦ ?_
  rw [Functor.map_comp, types_comp_apply, map_lift_apply, hh]

/-- When `U` is faithful, any morphism `k : Z ⟶ X₀` whose underlying map is `g` equals
`h.lift g hg`. -/
lemma lift_unique [U.Faithful] (h : IsInitialLift U f X₀ e f₀) {Z : B} (g : U.obj Z → U.obj X₀)
    (hg : ∀ i : ι, ∃ hᵢ : Z ⟶ Y i, ∀ z : U.obj Z, U.map hᵢ z = U.map (f₀ i) (g z))
    {k : Z ⟶ X₀} (hk : ∀ z : U.obj Z, U.map k z = g z) :
    k = h.lift g hg :=
  map_injective_ext U fun z ↦ (hk z).trans (h.map_lift_apply g hg z).symm

/-- Any two initial lifts `(X₁, e₁, f₁)` and `(X₂, e₂, f₂)` of the same `U`-structured source `f`
under a faithful functor `U` are canonically isomorphic over `X`. -/
@[expose] noncomputable def isoOfIsInitialLift [U.Faithful]
    {X₁ X₂ : B} {e₁ : U.obj X₁ = X} {e₂ : U.obj X₂ = X}
    {f₁ : ∀ i : ι, X₁ ⟶ Y i} {f₂ : ∀ i : ι, X₂ ⟶ Y i}
    (h₁ : IsInitialLift U f X₁ e₁ f₁) (h₂ : IsInitialLift U f X₂ e₂ f₂) :
    X₁ ≅ X₂ where
  hom := h₂.lift (fun x ↦ e₂.symm ▸ e₁ ▸ x) (fun i ↦ ⟨f₁ i, fun x ↦ by
    rw [h₁.map_apply, h₂.map_apply, eqRec_symm_apply]⟩)
  inv := h₁.lift (fun x ↦ e₁.symm ▸ e₂ ▸ x) (fun i ↦ ⟨f₂ i, fun x ↦ by
    rw [h₂.map_apply, h₁.map_apply, eqRec_symm_apply]⟩)
  hom_inv_id := by
    refine map_injective_ext U fun x ↦ ?_
    rw [Functor.map_comp, Functor.map_id, types_comp_apply, types_id_apply,
      map_lift_apply, map_lift_apply, eqRec_symm_apply, symm_eqRec_apply]
  inv_hom_id := by
    refine map_injective_ext U fun x ↦ ?_
    rw [Functor.map_comp, Functor.map_id, types_comp_apply, types_id_apply,
      map_lift_apply, map_lift_apply, eqRec_symm_apply, symm_eqRec_apply]

variable {X₁ X₂ : B} {e₁ : U.obj X₁ = X} {e₂ : U.obj X₂ = X}
  {f₁ : ∀ i : ι, X₁ ⟶ Y i} {f₂ : ∀ i : ι, X₂ ⟶ Y i}

/-- Unfolding equation for `PaperLib.CategoryTheory.IsInitialLift.isoOfIsInitialLift`. -/
lemma isoOfIsInitialLift_def [U.Faithful]
    (h₁ : IsInitialLift U f X₁ e₁ f₁) (h₂ : IsInitialLift U f X₂ e₂ f₂) :
    isoOfIsInitialLift h₁ h₂ =
      { hom := h₂.lift (fun x ↦ e₂.symm ▸ e₁ ▸ x) (fun i ↦ ⟨f₁ i, fun x ↦ by
          rw [h₁.map_apply, h₂.map_apply, eqRec_symm_apply]⟩)
        inv := h₁.lift (fun x ↦ e₁.symm ▸ e₂ ▸ x) (fun i ↦ ⟨f₂ i, fun x ↦ by
          rw [h₂.map_apply, h₁.map_apply, eqRec_symm_apply]⟩)
        hom_inv_id := (isoOfIsInitialLift h₁ h₂).hom_inv_id
        inv_hom_id := (isoOfIsInitialLift h₁ h₂).inv_hom_id } := by
  rfl

/-- Evaluating the underlying map of `(isoOfIsInitialLift h₁ h₂).hom` at `x : U.obj X₁` transports
`x` along `e₁` and `e₂.symm`. -/
@[simp, grind =]
lemma map_isoOfIsInitialLift_hom_apply [U.Faithful]
    (h₁ : IsInitialLift U f X₁ e₁ f₁) (h₂ : IsInitialLift U f X₂ e₂ f₂) (x : U.obj X₁) :
    U.map (isoOfIsInitialLift h₁ h₂).hom x = e₂.symm ▸ e₁ ▸ x := by
  dsimp [isoOfIsInitialLift]
  rw [map_lift_apply]

/-- Evaluating the underlying map of `(isoOfIsInitialLift h₁ h₂).inv` at `y : U.obj X₂` transports
`y` along `e₂` and `e₁.symm`. -/
@[simp, grind =]
lemma map_isoOfIsInitialLift_inv_apply [U.Faithful]
    (h₁ : IsInitialLift U f X₁ e₁ f₁) (h₂ : IsInitialLift U f X₂ e₂ f₂) (y : U.obj X₂) :
    U.map (isoOfIsInitialLift h₁ h₂).inv y = e₁.symm ▸ e₂ ▸ y := by
  dsimp [isoOfIsInitialLift]
  rw [map_lift_apply]

/-- The forward direction of `isoOfIsInitialLift h₁ h₂` commutes with `f₁ i` and `f₂ i`. -/
@[reassoc (attr := simp)]
lemma isoOfIsInitialLift_hom_comp [U.Faithful]
    (h₁ : IsInitialLift U f X₁ e₁ f₁) (h₂ : IsInitialLift U f X₂ e₂ f₂) (i : ι) :
    (isoOfIsInitialLift h₁ h₂).hom ≫ f₂ i = f₁ i := by
  refine map_injective_ext U fun x ↦ ?_
  rw [Functor.map_comp, types_comp_apply, map_isoOfIsInitialLift_hom_apply,
    h₂.map_apply, h₁.map_apply, eqRec_symm_apply]

/-- The inverse direction of `isoOfIsInitialLift h₁ h₂` commutes with `f₂ i` and `f₁ i`. -/
@[reassoc (attr := simp)]
lemma isoOfIsInitialLift_inv_comp [U.Faithful]
    (h₁ : IsInitialLift U f X₁ e₁ f₁) (h₂ : IsInitialLift U f X₂ e₂ f₂) (i : ι) :
    (isoOfIsInitialLift h₁ h₂).inv ≫ f₁ i = f₂ i := by
  refine map_injective_ext U fun y ↦ ?_
  rw [Functor.map_comp, types_comp_apply, map_isoOfIsInitialLift_inv_apply,
    h₁.map_apply, h₂.map_apply, eqRec_symm_apply]

/-- Uniqueness of the canonical morphism over `X` between two initial lifts of `f`. -/
lemma existsUnique_iso [U.Faithful]
    (h₁ : IsInitialLift U f X₁ e₁ f₁) (h₂ : IsInitialLift U f X₂ e₂ f₂) :
    ∃! u : X₁ ⟶ X₂, ∀ x : U.obj X₁, U.map u x = e₂.symm ▸ e₁ ▸ x := by
  refine ⟨(isoOfIsInitialLift h₁ h₂).hom, map_isoOfIsInitialLift_hom_apply h₁ h₂, fun u hu ↦ ?_⟩
  refine map_injective_ext U fun x ↦ ?_
  rw [hu x, map_isoOfIsInitialLift_hom_apply]

end IsInitialLift

end PaperLib.CategoryTheory

end InitialLifts

section InitialMorphisms

open CategoryTheory Category

namespace PaperLib.CategoryTheory

/- Universe variables `v`, `u`, `u'` represent the morphism universe `v` and object universe `u'`
of `B`, and the target universe `u` of `U : B ⥤ Type u`. -/
universe v u u'

variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)

/-- A morphism `m : A ⟶ B₀` in `B` is a *`U`-initial morphism* if for every object `Z : B` and
every function `g : U.obj Z → U.obj A`, `g` lifts to a morphism `g₀ : Z ⟶ A` in `B`
(`∀ z, U.map g₀ z = g z`) if and only if `U.map m ∘ g` lifts to a morphism `h : Z ⟶ B₀` in `B`
(`∀ z, U.map h z = U.map m (g z)`). -/
def IsInitialMorphism {A B₀ : B} (m : A ⟶ B₀) : Prop :=
  ∀ ⦃Z : B⦄ (g : U.obj Z → U.obj A),
    (∃ g₀ : Z ⟶ A, ∀ z : U.obj Z, U.map g₀ z = g z) ↔
      ∃ h : Z ⟶ B₀, ∀ z : U.obj Z, U.map h z = U.map m (g z)

/-- Unfolding characterization of `PaperLib.CategoryTheory.IsInitialMorphism`. -/
@[grind =]
lemma isInitialMorphism_iff {A B₀ : B} (m : A ⟶ B₀) :
    IsInitialMorphism U m ↔
      ∀ ⦃Z : B⦄ (g : U.obj Z → U.obj A),
        (∃ g₀ : Z ⟶ A, ∀ z : U.obj Z, U.map g₀ z = g z) ↔
          ∃ h : Z ⟶ B₀, ∀ z : U.obj Z, U.map h z = U.map m (g z) :=
  Iff.rfl

/-- A morphism `m : A ⟶ B₀` is a `U`-initial morphism if and only if `(A, rfl, fun _ ↦ m)` is an
initial lift of the singleton structured source `fun _ : PUnit ↦ U.map m`. -/
lemma isInitialMorphism_iff_isInitialLift_punit {A B₀ : B} (m : A ⟶ B₀) :
    IsInitialMorphism U m ↔
      IsInitialLift U (Y := fun _ : PUnit ↦ B₀) (fun _ x ↦ U.map m x) A rfl (fun _ ↦ m) := by
  rw [isInitialLift_iff, isInitialMorphism_iff]
  refine ⟨fun h ↦ ⟨fun _ _ ↦ rfl, fun Z g ↦ (h g).trans ⟨fun hg _ ↦ hg, fun hg ↦ hg PUnit.unit⟩⟩,
    fun h Z g ↦ (h.2 g).trans ⟨fun hg ↦ hg PUnit.unit, fun hg _ ↦ hg⟩⟩

/-- A morphism `m : A ⟶ B₀` in `B` is a *`U`-initial injection* if `m` is a `U`-initial morphism
and `U.map m : U.obj A → U.obj B₀` is injective. -/
def IsInitialInjection {A B₀ : B} (m : A ⟶ B₀) : Prop :=
  IsInitialMorphism U m ∧ Function.Injective (U.map m)

/-- Unfolding characterization of `PaperLib.CategoryTheory.IsInitialInjection`. -/
@[grind =]
lemma isInitialInjection_iff {A B₀ : B} (m : A ⟶ B₀) :
    IsInitialInjection U m ↔ IsInitialMorphism U m ∧ Function.Injective (U.map m) :=
  Iff.rfl

namespace IsInitialMorphism

variable {U}

/-- Existence of a lifted morphism `Z ⟶ A` from `IsInitialMorphism U m`. -/
lemma exists_lift {A B₀ Z : B} {m : A ⟶ B₀} (hm : IsInitialMorphism U m)
    (g : U.obj Z → U.obj A) (h : Z ⟶ B₀) (hcomm : ∀ z : U.obj Z, U.map h z = U.map m (g z)) :
    ∃ g₀ : Z ⟶ A, ∀ z : U.obj Z, U.map g₀ z = g z :=
  (hm g).2 ⟨h, hcomm⟩

/-- Noncomputably extract the lifted morphism `Z ⟶ A` from `IsInitialMorphism U m`. -/
noncomputable def lift {A B₀ Z : B} {m : A ⟶ B₀} (hm : IsInitialMorphism U m)
    (g : U.obj Z → U.obj A) (h : Z ⟶ B₀) (hcomm : ∀ z : U.obj Z, U.map h z = U.map m (g z)) :
    Z ⟶ A :=
  (hm.exists_lift g h hcomm).choose

/-- Unfolding equation for `PaperLib.CategoryTheory.IsInitialMorphism.lift`. -/
lemma lift_def {A B₀ Z : B} {m : A ⟶ B₀} (hm : IsInitialMorphism U m)
    (g : U.obj Z → U.obj A) (h : Z ⟶ B₀) (hcomm : ∀ z : U.obj Z, U.map h z = U.map m (g z)) :
    hm.lift g h hcomm = (hm.exists_lift g h hcomm).choose := by
  rfl

/-- Evaluating `U.map (hm.lift g h hcomm)` at `z : U.obj Z` recovers `g z`. -/
@[simp, grind =]
lemma map_lift_apply {A B₀ Z : B} {m : A ⟶ B₀} (hm : IsInitialMorphism U m)
    (g : U.obj Z → U.obj A) (h : Z ⟶ B₀) (hcomm : ∀ z : U.obj Z, U.map h z = U.map m (g z))
    (z : U.obj Z) : U.map (hm.lift g h hcomm) z = g z :=
  (hm.exists_lift g h hcomm).choose_spec z

/-- Postcomposing `hm.lift g h hcomm` with `m` recovers `h` when `U` is faithful. -/
@[reassoc (attr := simp)]
lemma lift_comp [U.Faithful] {A B₀ Z : B} {m : A ⟶ B₀} (hm : IsInitialMorphism U m)
    (g : U.obj Z → U.obj A) (h : Z ⟶ B₀) (hcomm : ∀ z : U.obj Z, U.map h z = U.map m (g z)) :
    hm.lift g h hcomm ≫ m = h := by
  refine U.map_injective (ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  rw [Functor.map_comp, types_comp_apply, map_lift_apply, hcomm]

/-- Every identity morphism in `B` is a `U`-initial morphism. -/
lemma id (U : B ⥤ Type u) (A : B) : IsInitialMorphism U (𝟙 A) := by
  intro Z g
  simp only [Functor.map_id, types_id_apply]

/-- Every isomorphism in `B` is a `U`-initial morphism. -/
lemma of_iso (U : B ⥤ Type u) {A B₀ : B} (f : A ⟶ B₀) [IsIso f] : IsInitialMorphism U f := by
  intro Z g
  refine ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ f, fun z ↦ by simp [hg₀ z]⟩,
    fun ⟨h, hh⟩ ↦ ⟨h ≫ inv f, fun z ↦ ?_⟩⟩
  rw [Functor.map_comp, types_comp_apply, hh z, ← types_comp_apply (U.map f) (U.map (inv f)),
    ← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id, types_id_apply]

/-- Composition of `U`-initial morphisms is a `U`-initial morphism. -/
lemma comp {A₁ A₂ A₃ : B} {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃}
    (hf : IsInitialMorphism U f) (hg : IsInitialMorphism U g) : IsInitialMorphism U (f ≫ g) := by
  intro Z k
  rw [hf k, hg (fun z ↦ U.map f (k z))]
  simp only [Functor.map_comp, types_comp_apply]

/-- Left-cancellation for `U`-initial morphisms: if `f ≫ g` is `U`-initial, so is `f`. -/
lemma of_comp {A₁ A₂ A₃ : B} {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃}
    (hfg : IsInitialMorphism U (f ≫ g)) : IsInitialMorphism U f := by
  intro Z k
  refine ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ f, fun z ↦ by simp [hg₀ z]⟩,
    fun ⟨h, hh⟩ ↦ (hfg k).2 ⟨h ≫ g, ?_⟩⟩
  intro z
  simp only [Functor.map_comp, types_comp_apply, hh z]

end IsInitialMorphism

namespace IsInitialInjection

variable {U}

/-- Every `U`-initial injection is a `U`-initial morphism. -/
lemma isInitialMorphism {A B₀ : B} {m : A ⟶ B₀} (hm : IsInitialInjection U m) :
    IsInitialMorphism U m :=
  hm.1

/-- The underlying function `U.map m` of a `U`-initial injection `m` is injective. -/
lemma injective {A B₀ : B} {m : A ⟶ B₀} (hm : IsInitialInjection U m) :
    Function.Injective (U.map m) :=
  hm.2

/-- Every identity morphism in `B` is a `U`-initial injection. -/
lemma id (U : B ⥤ Type u) (A : B) : IsInitialInjection U (𝟙 A) :=
  ⟨IsInitialMorphism.id U A, by rw [Functor.map_id]; exact Function.injective_id⟩

/-- Every isomorphism in `B` is a `U`-initial injection. -/
lemma of_iso (U : B ⥤ Type u) {A B₀ : B} (f : A ⟶ B₀) [IsIso f] : IsInitialInjection U f :=
  ⟨IsInitialMorphism.of_iso U f, (asIso (U.map f)).toEquiv.injective⟩

/-- Composition of `U`-initial injections is a `U`-initial injection. -/
lemma comp {A₁ A₂ A₃ : B} {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃}
    (hf : IsInitialInjection U f) (hg : IsInitialInjection U g) :
    IsInitialInjection U (f ≫ g) :=
  ⟨hf.isInitialMorphism.comp hg.isInitialMorphism,
    by rw [Functor.map_comp]; exact hg.injective.comp hf.injective⟩

/-- Left-cancellation for `U`-initial injections: if `f ≫ g` is a `U`-initial injection, then `f`
is a `U`-initial injection. -/
lemma of_comp {A₁ A₂ A₃ : B} {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃}
    (hfg : IsInitialInjection U (f ≫ g)) :
    IsInitialInjection U f :=
  ⟨hfg.isInitialMorphism.of_comp, fun _ _ hxy ↦ hfg.injective (by simp [hxy])⟩

/-- When `U` is faithful, every `U`-initial injection is a monomorphism in `B`. -/
lemma mono [U.Faithful] {A B₀ : B} {m : A ⟶ B₀} (hm : IsInitialInjection U m) : Mono m where
  right_cancellation _ _ h :=
    U.map_injective (ConcreteCategory.hom_ext _ _ fun x ↦
      hm.injective (by simpa using ConcreteCategory.congr_hom (congrArg U.map h) x))

/-- If `m₂ : A₂ ⟶ B₀` is a `U`-initial injection under a faithful functor `U`, any morphism
`m₁ : A₁ ⟶ B₀` with `Set.range (U.map m₁) ⊆ Set.range (U.map m₂)` factors uniquely through
`m₂`. -/
lemma existsUnique_factor [U.Faithful] {A₁ A₂ B₀ : B} (m₁ : A₁ ⟶ B₀) {m₂ : A₂ ⟶ B₀}
    (hm₂ : IsInitialInjection U m₂) (hrange : Set.range (U.map m₁) ⊆ Set.range (U.map m₂)) :
    ∃! f : A₁ ⟶ A₂, f ≫ m₂ = m₁ := by
  have hex : ∀ x : U.obj A₁, ∃ y : U.obj A₂, U.map m₂ y = U.map m₁ x :=
    fun x ↦ hrange ⟨x, rfl⟩
  choose g hg using hex
  have : Mono m₂ := hm₂.mono
  refine ⟨hm₂.isInitialMorphism.lift g m₁ (fun x ↦ (hg x).symm),
    hm₂.isInitialMorphism.lift_comp g m₁ (fun x ↦ (hg x).symm), fun f hf ↦ ?_⟩
  rw [← cancel_mono m₂, hf, hm₂.isInitialMorphism.lift_comp]

end IsInitialInjection

end PaperLib.CategoryTheory

end InitialMorphisms

section FinalSinkLifts

open CategoryTheory Category

namespace PaperLib.CategoryTheory

/- Universe variables `w`, `v`, `u`, `u'` index sink families, the morphism and object universes of
`B`, and the target universe `u` of `U : B ⥤ Type u`. -/
universe w v u u'

variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)

/-- Given a functor `U : B ⥤ Type u`, an indexing family `ι : Sort w`, a family of objects
`X : ι → B`, a set `Y : Type u`, and a `U`-structured sink `g : ∀ i : ι, U.obj (X i) → Y`, a triple
`(Y₀, e, g₀)` consisting of `Y₀ : B`, `e : U.obj Y₀ = Y`, and `g₀ : ∀ i : ι, X i ⟶ Y₀` is a *final
sink lift* of `g` if:
1. for every `i : ι` and `x : U.obj (X i)`, `U.map (g₀ i) x = e.symm ▸ g i x`, and
2. for every object `Z : B` and map `h : U.obj Y₀ → U.obj Z`, `h` lifts to a morphism `h₀ : Y₀ ⟶ Z`
   in `B` (`∀ y, U.map h₀ y = h y`) if and only if for every `i : ι` the composite
   `h ∘ U.map (g₀ i)` lifts to a morphism `kᵢ : X i ⟶ Z` in `B`
   (`∀ x, U.map kᵢ x = h (U.map (g₀ i) x)`). -/
def IsFinalSinkLift {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) (Y₀ : B) (e : U.obj Y₀ = Y) (g₀ : ∀ i : ι, X i ⟶ Y₀) : Prop :=
  (∀ (i : ι) (x : U.obj (X i)), U.map (g₀ i) x = e.symm ▸ g i x) ∧
    ∀ ⦃Z : B⦄ (h : U.obj Y₀ → U.obj Z),
      (∃ h₀ : Y₀ ⟶ Z, ∀ y : U.obj Y₀, U.map h₀ y = h y) ↔
        ∀ i : ι, ∃ k : X i ⟶ Z, ∀ x : U.obj (X i), U.map k x = h (U.map (g₀ i) x)

/-- Unfolding characterization of `PaperLib.CategoryTheory.IsFinalSinkLift`. -/
@[grind =]
lemma isFinalSinkLift_iff {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) (Y₀ : B) (e : U.obj Y₀ = Y) (g₀ : ∀ i : ι, X i ⟶ Y₀) :
    IsFinalSinkLift U g Y₀ e g₀ ↔
      (∀ (i : ι) (x : U.obj (X i)), U.map (g₀ i) x = e.symm ▸ g i x) ∧
        ∀ ⦃Z : B⦄ (h : U.obj Y₀ → U.obj Z),
          (∃ h₀ : Y₀ ⟶ Z, ∀ y : U.obj Y₀, U.map h₀ y = h y) ↔
            ∀ i : ι, ∃ k : X i ⟶ Z, ∀ x : U.obj (X i), U.map k x = h (U.map (g₀ i) x) :=
  Iff.rfl

namespace IsFinalSinkLift

variable {U} {ι : Sort w} {X : ι → B} {Y : Type u} {g : ∀ i : ι, U.obj (X i) → Y}
  {Y₀ : B} {e : U.obj Y₀ = Y} {g₀ : ∀ i : ι, X i ⟶ Y₀}

/-- Evaluating `U.map (g₀ i)` at `x : U.obj (X i)` agrees with `e.symm ▸ g i x`. -/
lemma map_apply (hFinal : IsFinalSinkLift U g Y₀ e g₀) (i : ι) (x : U.obj (X i)) :
    U.map (g₀ i) x = e.symm ▸ g i x :=
  hFinal.1 i x

/-- Equivalence characterizing when a function `h : U.obj Y₀ → U.obj Z` lifts to a morphism
`Y₀ ⟶ Z` in `B`. -/
lemma exists_lift_iff (hFinal : IsFinalSinkLift U g Y₀ e g₀) {Z : B} (h : U.obj Y₀ → U.obj Z) :
    (∃ h₀ : Y₀ ⟶ Z, ∀ y : U.obj Y₀, U.map h₀ y = h y) ↔
      ∀ i : ι, ∃ k : X i ⟶ Z, ∀ x : U.obj (X i), U.map k x = h (U.map (g₀ i) x) :=
  hFinal.2 h

/-- Existence of a lifted morphism `Y₀ ⟶ Z` for a map `h : U.obj Y₀ → U.obj Z` whose precomposites
with `g₀ i` lift to `X i ⟶ Z`. -/
lemma exists_lift (hFinal : IsFinalSinkLift U g Y₀ e g₀) {Z : B} (h : U.obj Y₀ → U.obj Z)
    (hh : ∀ i : ι, ∃ k : X i ⟶ Z, ∀ x : U.obj (X i), U.map k x = h (U.map (g₀ i) x)) :
    ∃ h₀ : Y₀ ⟶ Z, ∀ y : U.obj Y₀, U.map h₀ y = h y :=
  (hFinal.exists_lift_iff h).2 hh

/-- Noncomputably extract the lifted morphism `Y₀ ⟶ Z` for a map `h : U.obj Y₀ → U.obj Z` whose
precomposites with `g₀ i` lift to `X i ⟶ Z`. -/
noncomputable def lift (hFinal : IsFinalSinkLift U g Y₀ e g₀) {Z : B} (h : U.obj Y₀ → U.obj Z)
    (hh : ∀ i : ι, ∃ k : X i ⟶ Z, ∀ x : U.obj (X i), U.map k x = h (U.map (g₀ i) x)) :
    Y₀ ⟶ Z :=
  (hFinal.exists_lift h hh).choose

/-- Unfolding equation for `PaperLib.CategoryTheory.IsFinalSinkLift.lift`. -/
lemma lift_def (hFinal : IsFinalSinkLift U g Y₀ e g₀) {Z : B} (h : U.obj Y₀ → U.obj Z)
    (hh : ∀ i : ι, ∃ k : X i ⟶ Z, ∀ x : U.obj (X i), U.map k x = h (U.map (g₀ i) x)) :
    hFinal.lift h hh = (hFinal.exists_lift h hh).choose := by
  rfl

/-- Evaluating `U.map (hFinal.lift h hh)` at `y : U.obj Y₀` recovers `h y`. -/
@[simp, grind =]
lemma map_lift_apply (hFinal : IsFinalSinkLift U g Y₀ e g₀) {Z : B} (h : U.obj Y₀ → U.obj Z)
    (hh : ∀ i : ι, ∃ k : X i ⟶ Z, ∀ x : U.obj (X i), U.map k x = h (U.map (g₀ i) x))
    (y : U.obj Y₀) : U.map (hFinal.lift h hh) y = h y :=
  (hFinal.exists_lift h hh).choose_spec y

/-- Precomposing `hFinal.lift` with each sink leg `g₀ i` recovers the given morphism `kᵢ i` when
`U` is faithful. -/
@[reassoc]
lemma lift_comp [U.Faithful] (hFinal : IsFinalSinkLift U g Y₀ e g₀) {Z : B}
    (h : U.obj Y₀ → U.obj Z) (kᵢ : ∀ i : ι, X i ⟶ Z)
    (hk : ∀ (i : ι) (x : U.obj (X i)), U.map (kᵢ i) x = h (U.map (g₀ i) x)) (i : ι) :
    g₀ i ≫ hFinal.lift h (fun j ↦ ⟨kᵢ j, hk j⟩) = kᵢ i := by
  refine U.map_injective (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [Functor.map_comp, types_comp_apply, map_lift_apply, hk]

/-- When `U` is faithful, any morphism `m : Y₀ ⟶ Z` whose underlying map is `h` equals
`hFinal.lift h hh`. -/
lemma lift_unique [U.Faithful] (hFinal : IsFinalSinkLift U g Y₀ e g₀) {Z : B}
    (h : U.obj Y₀ → U.obj Z)
    (hh : ∀ i : ι, ∃ k : X i ⟶ Z, ∀ x : U.obj (X i), U.map k x = h (U.map (g₀ i) x))
    {m : Y₀ ⟶ Z} (hm : ∀ y : U.obj Y₀, U.map m y = h y) :
    m = hFinal.lift h hh :=
  U.map_injective (ConcreteCategory.hom_ext _ _ fun y ↦
    (hm y).trans (hFinal.map_lift_apply h hh y).symm)

end IsFinalSinkLift

/-- Bundled cocone target `(obj, map)` over a set `Y : Type u` with respect to `U : B ⥤ Type u`,
consisting of an object `obj : B` and a function `map : Y → U.obj obj`. -/
structure SinkCoconeTarget (Y : Type u) where
  /-- The target object `Z : B`. -/
  obj : B
  /-- The underlying map `Y → U.obj Z`. -/
  map : Y → U.obj obj

namespace SinkCoconeTarget

/-- Extensionality for `PaperLib.CategoryTheory.SinkCoconeTarget` along an equality of target
objects and transported underlying maps. -/
@[ext (iff := false)]
lemma ext {Y : Type u} {t₁ t₂ : SinkCoconeTarget U Y} (hobj : t₁.obj = t₂.obj)
    (hmap : ∀ y : Y, U.map (eqToHom hobj) (t₁.map y) = t₂.map y) : t₁ = t₂ := by
  cases t₁
  cases t₂
  cases hobj
  congr
  funext y
  simpa using hmap y

/-- Compatibility predicate asserting that a cocone target `t : SinkCoconeTarget U Y` is compatible
with the `U`-structured sink `g : ∀ i : ι, U.obj (X i) → Y`: for every `i : ι` the composite
`t.map ∘ g i` lifts to a morphism `X i ⟶ t.obj` in `B`. -/
def IsCompatible {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) (t : SinkCoconeTarget U Y) : Prop :=
  ∀ i : ι, ∃ k : X i ⟶ t.obj, ∀ x : U.obj (X i), U.map k x = t.map (g i x)

/-- Unfolding characterization of `PaperLib.CategoryTheory.SinkCoconeTarget.IsCompatible`. -/
@[grind =]
lemma isCompatible_iff {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) (t : SinkCoconeTarget U Y) :
    IsCompatible U g t ↔
      ∀ i : ι, ∃ k : X i ⟶ t.obj, ∀ x : U.obj (X i), U.map k x = t.map (g i x) :=
  Iff.rfl

namespace IsCompatible

variable {U} {ι : Sort w} {X : ι → B} {Y : Type u} {g : ∀ i : ι, U.obj (X i) → Y}
  {t : SinkCoconeTarget U Y}

/-- Existence of a lifted morphism `X i ⟶ t.obj` for the `i`-th leg of a compatible sink cocone
target `t`. -/
lemma exists_lift (ht : IsCompatible U g t) (i : ι) :
    ∃ k : X i ⟶ t.obj, ∀ x : U.obj (X i), U.map k x = t.map (g i x) :=
  ht i

/-- Chosen lifted morphism `X i ⟶ t.obj` for a compatible sink cocone target `t`. -/
noncomputable def liftHom (ht : IsCompatible U g t) (i : ι) : X i ⟶ t.obj :=
  (ht.exists_lift i).choose

/-- Unfolding equation for `PaperLib.CategoryTheory.SinkCoconeTarget.IsCompatible.liftHom`. -/
lemma liftHom_def (ht : IsCompatible U g t) (i : ι) :
    ht.liftHom i = (ht.exists_lift i).choose := by
  rfl

/-- Evaluating `U.map (ht.liftHom i)` at `x : U.obj (X i)` recovers `t.map (g i x)`. -/
@[simp, grind =]
lemma map_liftHom_apply (ht : IsCompatible U g t) (i : ι) (x : U.obj (X i)) :
    U.map (ht.liftHom i) x = t.map (g i x) :=
  (ht.exists_lift i).choose_spec x

end IsCompatible

end SinkCoconeTarget

end PaperLib.CategoryTheory

end FinalSinkLifts
