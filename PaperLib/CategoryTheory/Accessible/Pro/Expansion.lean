module

public import PaperLib.CategoryTheory.Accessible.Pro.Basic
public import Mathlib.CategoryTheory.PUnit

/-!
# Mardešić–Segal Expansions, Dense Functors, and the Abstract Shape Category

Building on `PaperLib.CategoryTheory.Accessible.Pro.Basic`, this module develops the categorical
theory of $\mathcal{P}$-expansions and abstract shape categories in the sense of Mardešić and
Segal (*Shape Theory*, North-Holland, 1982, Chapter I, §§ 2.1, 2.3, and 4.1):

1. **Cone lifts and induced pro-morphisms**: Given a functor `I : P ⥤ T` between categories
   sharing morphism universe `v`, any compatible cone `p : (Functor.const J).obj X ⟶ F ⋙ I` over
   a small cofiltered diagram `F : J ⥤ P` lifts to `coneToPro I X F p : Pro.const.obj X ⟶
   Pro.mk (F ⋙ I)`, while any pro-morphism `f : Pro.mk F ⟶ Pro.mk G` induces
   `mapPresented I F G f : Pro.mk (F ⋙ I) ⟶ Pro.mk (G ⋙ I)` via `limCompMapIso`.
2. **$\mathcal{P}$-expansions and the Mardešić–Segal approximation criterion**: `(F, p)` is an
   `I`-expansion of `X` (`IsExpansion I X F p`) if postcomposition with `mapPresented I F G`
   identifies `Pro.mk F ⟶ Pro.mk G` bijectively with `Pro.const.obj X ⟶ Pro.mk (G ⋙ I)` for every
   small cofiltered diagram `G : K ⥤ P`. Theorem `isExpansion_iff_approx` proves that this
   universal property holds if and only if `(F, p)` satisfies Mardešić–Segal's approximation
   conditions `(AE1)` (`HasApproxProperty1`) and `(AE2)` (`HasApproxProperty2`).
3. **Essential uniqueness and rudimentary expansions**: Any two `I`-expansions of `X` are
   connected by a unique compatible isomorphism `IsExpansion.uniqueIso` in `Pro P` obeying the
   identity and transitivity cocycle laws (`uniqueIso_self`, `uniqueIso_trans`). When `I` is full
   and faithful, every object `I.obj P₀` admits the rudimentary single-stage expansion
   `IsExpansion.rudimentary`.
4. **Pro-dense functors and the abstract shape category**: When every object of `T` admits an
   `I`-expansion (`IsDenseFunctor I`), the shape category `ShapeCategory hI` is constructed on
   objects `ShapeCategory.of X` with hom-sets canonically identified via `shapeHomEquiv` with
   `Pro.mk F_X ⟶ Pro.mk F_Y` for arbitrary `I`-expansions of `X` and `Y`. The shape functor
   `shapeFunctor hI : T ⥤ ShapeCategory hI` satisfies `shapeFunctorCompFullyFaithful` whenever `I`
   is full and faithful.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.Pro.coneToPro`: canonical morphism
  `Pro.const.obj X ⟶ Pro.mk (F ⋙ I)` induced by a cone `p : (Functor.const J).obj X ⟶ F ⋙ I`.
* `PaperLib.CategoryTheory.Pro.mapPresented`: induced morphism
  `Pro.mk (F ⋙ I) ⟶ Pro.mk (G ⋙ I)` on cofiltered presentations.
* `PaperLib.CategoryTheory.Pro.IsExpansion`, `PaperLib.CategoryTheory.Pro.HasApproxProperty1`,
  `PaperLib.CategoryTheory.Pro.HasApproxProperty2`: Mardešić–Segal `I`-expansions and
  approximation properties `(AE1)` and `(AE2)`.
* `PaperLib.CategoryTheory.Pro.IsExpansion.uniqueIso`: canonical comparison isomorphism between
  two `I`-expansions of the same object.
* `PaperLib.CategoryTheory.Pro.rudimentaryCone`: identity cone over the single-stage constant
  diagram at `P₀`.
* `PaperLib.CategoryTheory.Pro.IsDenseFunctor`, `PaperLib.CategoryTheory.Pro.ShapeCategory`,
  `PaperLib.CategoryTheory.Pro.shapeFunctor`, `PaperLib.CategoryTheory.Pro.shapeHomEquiv`,
  `PaperLib.CategoryTheory.Pro.shapeFunctorCompFullyFaithful`: Mardešić–Segal dense functors,
  the abstract shape category, and full faithfulness of `I ⋙ shapeFunctor hI`.

## Main results

* `PaperLib.CategoryTheory.Pro.coneToPro_comp_π`,
  `PaperLib.CategoryTheory.Pro.const_map_comp_coneToPro`: projection compatibility and naturality
  of `coneToPro`.
* `PaperLib.CategoryTheory.Pro.mapPresented_id`, `PaperLib.CategoryTheory.Pro.mapPresented_comp`,
  `PaperLib.CategoryTheory.Pro.mapPresented_comp_π`: functoriality and stage compatibility of
  `mapPresented`.
* `PaperLib.CategoryTheory.Pro.isExpansion_iff_approx`: equivalence between `IsExpansion` and
  `HasApproxProperty1 ∧ HasApproxProperty2`.
* `PaperLib.CategoryTheory.Pro.IsExpansion.existsUnique`,
  `PaperLib.CategoryTheory.Pro.IsExpansion.hom_ext`: universal existence/uniqueness and
  cancellation for `I`-expansions.
* `PaperLib.CategoryTheory.Pro.IsExpansion.uniqueIso_self`,
  `PaperLib.CategoryTheory.Pro.IsExpansion.uniqueIso_trans`: identity and transitivity cocycle
  laws for `IsExpansion.uniqueIso`.
* `PaperLib.CategoryTheory.Pro.IsExpansion.rudimentary`: single-stage expansion of `I.obj P₀`
  when `I` is full and faithful.
* `PaperLib.CategoryTheory.Pro.shapeHomEquiv_id`,
  `PaperLib.CategoryTheory.Pro.shapeHomEquiv_comp`,
  `PaperLib.CategoryTheory.Pro.shapeHomEquiv_shapeFunctor_map`: functoriality and compatibility
  of `shapeHomEquiv`.

## References

* S. Mardešić and J. Segal, *Shape Theory — The Inverse System Approach*, North-Holland
  Mathematical Library 26, North-Holland, Amsterdam, 1982, Chapter I, §§2.1, 2.3, and 4.1,
  doi:10.1016/c2009-0-07328-0.
* J. Dydak and J. Segal, *Shape Theory*, Lecture Notes in Mathematics 688, Springer-Verlag,
  Berlin, 1978, doi:10.1007/bfb0067572.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti

namespace PaperLib.CategoryTheory.Pro

universe v u₁ u₂

/-! ### Cone lifts and induced morphisms on presentations -/

section ConeAndPresented

variable {P : Type u₁} [Category.{v} P] {T : Type u₂} [Category.{v} T]

/-- Lift a compatible cone `p : (Functor.const J).obj X ⟶ F ⋙ I` in `T` to a pro-morphism
`Pro.const.obj X ⟶ Pro.mk (F ⋙ I)` in `Pro T`. -/
def coneToPro (I : P ⥤ T) (X : T) {J : Type v} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ P) (p : (Functor.const J).obj X ⟶ F ⋙ I) :
    Pro.const.obj X ⟶ Pro.mk (F ⋙ I) :=
  Pro.lift
    { pt := Pro.const.obj X
      π :=
        { app := fun j ↦ Pro.const.map (p.app j)
          naturality := fun j₁ j₂ a ↦ by
            have h := p.naturality a
            dsimp at h ⊢
            rw [Category.id_comp, ← Functor.map_comp, ← h, Category.id_comp] } }

/-- Postcomposing `coneToPro I X F p` with the `j`-th stage projection recovers
`Pro.const.map (p.app j)`. -/
@[reassoc (attr := simp), grind =]
theorem coneToPro_comp_π (I : P ⥤ T) (X : T) {J : Type v} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ P) (p : (Functor.const J).obj X ⟶ F ⋙ I) (j : J) :
    coneToPro I X F p ≫ Pro.π (F ⋙ I) j = Pro.const.map (p.app j) :=
  Pro.lift_π _ j

/-- Naturality of `coneToPro` under precomposition with `Pro.const.map u` for `u : X ⟶ Y`. -/
@[reassoc (attr := simp), grind =]
theorem const_map_comp_coneToPro (I : P ⥤ T) {X Y : T} (u : X ⟶ Y)
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ P) (p : (Functor.const J).obj Y ⟶ F ⋙ I) :
    Pro.const.map u ≫ coneToPro I Y F p =
      coneToPro I X F ((Functor.const J).map u ≫ p) := by
  apply Pro.hom_ext
  intro j
  simp [← Functor.map_comp]

/-- Induced pro-morphism `Pro.mk (F ⋙ I) ⟶ Pro.mk (G ⋙ I)` in `Pro T` associated to a morphism
`f : Pro.mk F ⟶ Pro.mk G` in `Pro P`. -/
def mapPresented (I : P ⥤ T) {J : Type v} [SmallCategory J] [IsCofiltered J]
    {K : Type v} [SmallCategory K] [IsCofiltered K]
    (F : J ⥤ P) (G : K ⥤ P) (f : Pro.mk F ⟶ Pro.mk G) :
    Pro.mk (F ⋙ I) ⟶ Pro.mk (G ⋙ I) :=
  (limCompMapIso I J).inv.app F ≫ (map I).map f ≫ (limCompMapIso I K).hom.app G

/-- `mapPresented` preserves identity morphisms on presented pro-objects. -/
@[simp, grind =]
theorem mapPresented_id (I : P ⥤ T) {J : Type v} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ P) :
    mapPresented I F F (𝟙 (Pro.mk F)) = 𝟙 (Pro.mk (F ⋙ I)) := by
  simp [mapPresented]

/-- `mapPresented` preserves composition of morphisms between presented pro-objects. -/
@[simp, grind =]
theorem mapPresented_comp (I : P ⥤ T)
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {K : Type v} [SmallCategory K] [IsCofiltered K]
    {L : Type v} [SmallCategory L] [IsCofiltered L]
    (F : J ⥤ P) (G : K ⥤ P) (H : L ⥤ P)
    (f : Pro.mk F ⟶ Pro.mk G) (g : Pro.mk G ⟶ Pro.mk H) :
    mapPresented I F H (f ≫ g) = mapPresented I F G f ≫ mapPresented I G H g := by
  simp [mapPresented, Functor.map_comp]

/-- Stage projection compatibility for `mapPresented`. -/
@[reassoc (attr := simp), grind =]
theorem mapPresented_comp_π (I : P ⥤ T)
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {K : Type v} [SmallCategory K] [IsCofiltered K]
    (F : J ⥤ P) (G : K ⥤ P) (f : Pro.mk F ⟶ Pro.mk G) (k : K) :
    mapPresented I F G f ≫ Pro.π (G ⋙ I) k =
      (limCompMapIso I J).inv.app F ≫ (map I).map (f ≫ Pro.π G k) ≫
        (constCompMapIso I).hom.app (G.obj k) := by
  dsimp only [mapPresented]
  rw [Functor.map_comp, Category.assoc, Category.assoc, ← map_π_comp_constCompMapIso_hom,
    Category.assoc]

@[reassoc]
private theorem mapPresented_stage_comp_π (I : P ⥤ T)
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {K : Type v} [SmallCategory K] [IsCofiltered K]
    (F : J ⥤ P) (G : K ⥤ P) {f : Pro.mk F ⟶ Pro.mk G} {k : K} {j : J}
    {g : F.obj j ⟶ G.obj k} (hf : f ≫ Pro.π G k = Pro.π F j ≫ Pro.const.map g) :
    mapPresented I F G f ≫ Pro.π (G ⋙ I) k =
      Pro.π (F ⋙ I) j ≫ Pro.const.map (I.map g) := by
  rw [mapPresented_comp_π, hf, Functor.map_comp, Category.assoc,
    map_const_map_comp_constCompMapIso_hom, map_π_comp_constCompMapIso_hom_assoc,
    Iso.inv_hom_id_app_assoc]

end ConeAndPresented

/-! ### `I`-expansions and the Mardešić–Segal approximation criterion -/

section Expansion

variable {P : Type u₁} [Category.{v} P] {T : Type u₂} [Category.{v} T]

/-- A small cofiltered diagram `F : J ⥤ P` equipped with a cone
`p : (Functor.const J).obj X ⟶ F ⋙ I` in `T` is an `I`-expansion of `X` if for every small
cofiltered diagram `G : K ⥤ P`, postcomposition with `mapPresented I F G` induces a bijection
`(Pro.mk F ⟶ Pro.mk G) ≃ (Pro.const.obj X ⟶ Pro.mk (G ⋙ I))`. -/
@[expose]
def IsExpansion (I : P ⥤ T) (X : T) {J : Type v} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ P) (p : (Functor.const J).obj X ⟶ F ⋙ I) : Prop :=
  ∀ {K : Type v} [SmallCategory K] [IsCofiltered K] (G : K ⥤ P),
    Function.Bijective (fun f : Pro.mk F ⟶ Pro.mk G ↦ coneToPro I X F p ≫ mapPresented I F G f)

/-- Mardešić–Segal approximation condition `(AE1)`: every arrow `h : X ⟶ I.obj P₀` in `T` factors
as `p.app j ≫ I.map f` for some stage `j : J` and arrow `f : F.obj j ⟶ P₀` in `P`. -/
@[expose]
def HasApproxProperty1 (I : P ⥤ T) (X : T) {J : Type v} [SmallCategory J]
    (F : J ⥤ P) (p : (Functor.const J).obj X ⟶ F ⋙ I) : Prop :=
  ∀ (P₀ : P) (h : X ⟶ I.obj P₀), ∃ (j : J) (f : F.obj j ⟶ P₀), p.app j ≫ I.map f = h

/-- Mardešić–Segal approximation condition `(AE2)`: whenever `p.app j ≫ I.map f₁ =
p.app j ≫ I.map f₂` for `f₁, f₂ : F.obj j ⟶ P₀`, some transition arrow `a : k ⟶ j` in `J`
equalizes `f₁` and `f₂` along `F`. -/
@[expose]
def HasApproxProperty2 (I : P ⥤ T) (X : T) {J : Type v} [SmallCategory J]
    (F : J ⥤ P) (p : (Functor.const J).obj X ⟶ F ⋙ I) : Prop :=
  ∀ (P₀ : P) (j : J) (f₁ f₂ : F.obj j ⟶ P₀),
    p.app j ≫ I.map f₁ = p.app j ≫ I.map f₂ → ∃ (k : J) (a : k ⟶ j), F.map a ≫ f₁ = F.map a ≫ f₂

private abbrev RudimentaryIdx : Type v := AsSmall.{v} (Discrete PUnit)

private def rudimentaryStar : RudimentaryIdx.{v} :=
  AsSmall.up.obj ⟨PUnit.unit⟩

private theorem isIso_π_const_comp (I : P ⥤ T) (P₀ : P) :
    IsIso (Pro.π ((Functor.const RudimentaryIdx.{v}).obj P₀ ⋙ I) rudimentaryStar) := by
  have hcomp :
      Pro.lim.map (Functor.constComp RudimentaryIdx.{v} P₀ I).hom ≫
        (Pro.mkConstIso (I := RudimentaryIdx.{v}) (I.obj P₀)).hom =
      Pro.π ((Functor.const RudimentaryIdx.{v}).obj P₀ ⋙ I) rudimentaryStar := by
    rw [← Pro.π_const (I := RudimentaryIdx.{v}) (I.obj P₀) rudimentaryStar, Pro.lim_map_π]
    simp
  rw [← hcomp]
  infer_instance

private theorem approx_single_object {I : P ⥤ T} {X : T}
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {F : J ⥤ P} {p : (Functor.const J).obj X ⟶ F ⋙ I}
    (h1 : HasApproxProperty1 I X F p) (h2 : HasApproxProperty2 I X F p)
    (P₀ : P) (h : X ⟶ I.obj P₀) :
    ∃! u : Pro.mk F ⟶ Pro.const.obj P₀,
      ∃ (j : J) (f : F.obj j ⟶ P₀),
        u = Pro.π F j ≫ Pro.const.map f ∧ p.app j ≫ I.map f = h := by
  obtain ⟨j₀, f₀, hf₀⟩ := h1 P₀ h
  refine ⟨Pro.π F j₀ ≫ Pro.const.map f₀, ⟨j₀, f₀, rfl, hf₀⟩, ?_⟩
  rintro u ⟨j, f, rfl, hf⟩
  let m : J := IsCofiltered.min j j₀
  let w₁ : m ⟶ j := IsCofiltered.minToLeft j j₀
  let w₂ : m ⟶ j₀ := IsCofiltered.minToRight j j₀
  have hp₁ : p.app m ≫ I.map (F.map w₁) = p.app j := by
    have hnat := p.naturality w₁
    dsimp at hnat
    simpa using hnat.symm
  have hp₂ : p.app m ≫ I.map (F.map w₂) = p.app j₀ := by
    have hnat := p.naturality w₂
    dsimp at hnat
    simpa using hnat.symm
  have heq : p.app m ≫ I.map (F.map w₁ ≫ f) = p.app m ≫ I.map (F.map w₂ ≫ f₀) := by
    rw [Functor.map_comp, Functor.map_comp, reassoc_of% hp₁, reassoc_of% hp₂, hf, hf₀]
  obtain ⟨k, a, ha⟩ := h2 P₀ m (F.map w₁ ≫ f) (F.map w₂ ≫ f₀) heq
  apply (π_comp_const_map_eq_iff F f f₀).mpr
  refine ⟨k, a ≫ w₁, a ≫ w₂, ?_⟩
  simpa [Functor.map_comp] using ha

/-- **Mardešić–Segal Criterion**: a compatible cone `(F, p)` in `T` over a small cofiltered
diagram `F : J ⥤ P` is an `I`-expansion of `X` if and only if it satisfies `(AE1)` and `(AE2)`. -/
theorem isExpansion_iff_approx (I : P ⥤ T) (X : T)
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ P) (p : (Functor.const J).obj X ⟶ F ⋙ I) :
    IsExpansion I X F p ↔ HasApproxProperty1 I X F p ∧ HasApproxProperty2 I X F p := by
  constructor
  · intro hexp
    refine ⟨?_, ?_⟩
    · intro P₀ h
      let C₀ : RudimentaryIdx.{v} ⥤ P := (Functor.const RudimentaryIdx.{v}).obj P₀
      have : IsIso (Pro.π (C₀ ⋙ I) rudimentaryStar) := isIso_π_const_comp I P₀
      let r : Pro.const.obj X ⟶ Pro.mk (C₀ ⋙ I) :=
        Pro.const.map h ≫ inv (Pro.π (C₀ ⋙ I) rudimentaryStar)
      obtain ⟨u, hu⟩ := (hexp C₀).2 r
      obtain ⟨j, f, huf⟩ := hom_const_exists_eq_π_comp_const_map (u ≫ Pro.π C₀ rudimentaryStar)
      refine ⟨j, f, Pro.const.fullyFaithful.map_injective ?_⟩
      have hleg := congrArg (fun m ↦ m ≫ Pro.π (C₀ ⋙ I) rudimentaryStar) hu
      dsimp at hleg
      rw [Category.assoc, mapPresented_stage_comp_π I F C₀ huf, coneToPro_comp_π_assoc,
        ← Functor.map_comp] at hleg
      dsimp only [r] at hleg
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at hleg
      exact hleg
    · intro P₀ j f₁ f₂ hf
      let C₀ : RudimentaryIdx.{v} ⥤ P := (Functor.const RudimentaryIdx.{v}).obj P₀
      have : IsIso (Pro.π (C₀ ⋙ I) rudimentaryStar) := isIso_π_const_comp I P₀
      have : IsIso (Pro.π C₀ rudimentaryStar) := by
        rw [Pro.π_const]
        infer_instance
      let u₁ : Pro.mk F ⟶ Pro.mk C₀ :=
        (Pro.π F j ≫ Pro.const.map f₁) ≫ inv (Pro.π C₀ rudimentaryStar)
      let u₂ : Pro.mk F ⟶ Pro.mk C₀ :=
        (Pro.π F j ≫ Pro.const.map f₂) ≫ inv (Pro.π C₀ rudimentaryStar)
      have hu₁ : u₁ ≫ Pro.π C₀ rudimentaryStar = Pro.π F j ≫ Pro.const.map f₁ := by
        simp [u₁]
      have hu₂ : u₂ ≫ Pro.π C₀ rudimentaryStar = Pro.π F j ≫ Pro.const.map f₂ := by
        simp [u₂]
      have heq : coneToPro I X F p ≫ mapPresented I F C₀ u₁ =
          coneToPro I X F p ≫ mapPresented I F C₀ u₂ := by
        rw [← cancel_mono (Pro.π (C₀ ⋙ I) rudimentaryStar), Category.assoc, Category.assoc,
          mapPresented_stage_comp_π I F C₀ hu₁, mapPresented_stage_comp_π I F C₀ hu₂,
          coneToPro_comp_π_assoc, coneToPro_comp_π_assoc, ← Functor.map_comp, ← Functor.map_comp,
          hf]
      have hu₁₂ : u₁ = u₂ := (hexp C₀).1 heq
      have hstage : Pro.π F j ≫ Pro.const.map f₁ = Pro.π F j ≫ Pro.const.map f₂ := by
        rw [← hu₁, ← hu₂, hu₁₂]
      exact (π_comp_const_map_eq_iff' F f₁ f₂).mp hstage
  · rintro ⟨h1, h2⟩ K _ _ G
    constructor
    · intro f₁ f₂ hf
      apply Pro.hom_ext
      intro k
      obtain ⟨j₁, g₁, hg₁⟩ := hom_const_exists_eq_π_comp_const_map (f₁ ≫ Pro.π G k)
      obtain ⟨j₂, g₂, hg₂⟩ := hom_const_exists_eq_π_comp_const_map (f₂ ≫ Pro.π G k)
      have hleg := congrArg (fun m ↦ m ≫ Pro.π (G ⋙ I) k) hf
      dsimp at hleg
      rw [Category.assoc, Category.assoc, mapPresented_stage_comp_π I F G hg₁,
        mapPresented_stage_comp_π I F G hg₂, coneToPro_comp_π_assoc, coneToPro_comp_π_assoc,
        ← Functor.map_comp, ← Functor.map_comp] at hleg
      have hcomp := Pro.const.fullyFaithful.map_injective hleg
      have huniq := approx_single_object h1 h2 (G.obj k) (p.app j₁ ≫ I.map g₁)
      have h₁ : f₁ ≫ Pro.π G k = huniq.choose :=
        huniq.unique ⟨j₁, g₁, hg₁, rfl⟩ huniq.choose_spec.1
      have h₂ : f₂ ≫ Pro.π G k = huniq.choose :=
        huniq.unique ⟨j₂, g₂, hg₂, hcomp.symm⟩ huniq.choose_spec.1
      exact h₁.trans h₂.symm
    · intro r
      let h : ∀ k : K, X ⟶ I.obj (G.obj k) :=
        fun k ↦ Pro.const.preimage (r ≫ Pro.π (G ⋙ I) k)
      have hh : ∀ k : K, Pro.const.map (h k) = r ≫ Pro.π (G ⋙ I) k := fun k ↦ by
        simp [h]
      let u : ∀ k : K, Pro.mk F ⟶ Pro.const.obj (G.obj k) :=
        fun k ↦ (approx_single_object h1 h2 (G.obj k) (h k)).choose
      have hu : ∀ k : K, ∃ (j : J) (g : F.obj j ⟶ G.obj k),
          u k = Pro.π F j ≫ Pro.const.map g ∧ p.app j ≫ I.map g = h k :=
        fun k ↦ (approx_single_object h1 h2 (G.obj k) (h k)).choose_spec.1
      let c : Cone (G ⋙ Pro.const) :=
        { pt := Pro.mk F
          π :=
            { app := u
              naturality := fun k₁ k₂ b ↦ by
                dsimp
                rw [Category.id_comp]
                obtain ⟨j₁, g₁, hug₁, hpg₁⟩ := hu k₁
                have hcomp : p.app j₁ ≫ I.map (g₁ ≫ G.map b) = h k₂ := by
                  apply Pro.const.fullyFaithful.map_injective
                  rw [Functor.map_comp I, reassoc_of% hpg₁, Functor.map_comp, hh k₁, hh k₂,
                    Category.assoc]
                  exact r ≫= Pro.π_naturality (G ⋙ I) b
                have huniq := approx_single_object h1 h2 (G.obj k₂) (h k₂)
                have hleft : u k₁ ≫ Pro.const.map (G.map b) = huniq.choose :=
                  huniq.unique
                    ⟨j₁, g₁ ≫ G.map b, by rw [hug₁, Category.assoc, ← Functor.map_comp], hcomp⟩
                    huniq.choose_spec.1
                exact hleft.symm } }
      refine ⟨Pro.lift c, ?_⟩
      apply Pro.hom_ext
      intro k
      obtain ⟨j, g, hug, hpg⟩ := hu k
      have hleg : Pro.lift c ≫ Pro.π G k = Pro.π F j ≫ Pro.const.map g := by
        simp [c, hug]
      rw [Category.assoc, mapPresented_stage_comp_π I F G hleg, coneToPro_comp_π_assoc,
        ← Functor.map_comp, hpg, hh k]

/-- Existence and uniqueness of the lift `Pro.mk F ⟶ Pro.mk G` along an `I`-expansion `(F, p)`. -/
theorem IsExpansion.existsUnique {I : P ⥤ T} {X : T}
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {F : J ⥤ P} {p : (Functor.const J).obj X ⟶ F ⋙ I}
    (hp : IsExpansion I X F p)
    {K : Type v} [SmallCategory K] [IsCofiltered K]
    (G : K ⥤ P) (h : Pro.const.obj X ⟶ Pro.mk (G ⋙ I)) :
    ∃! f : Pro.mk F ⟶ Pro.mk G, coneToPro I X F p ≫ mapPresented I F G f = h :=
  (hp G).existsUnique h

/-- Cancellation of `coneToPro I X F p ≫ mapPresented I F G -` for an `I`-expansion `(F, p)`. -/
theorem IsExpansion.hom_ext {I : P ⥤ T} {X : T}
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {F : J ⥤ P} {p : (Functor.const J).obj X ⟶ F ⋙ I}
    (hp : IsExpansion I X F p)
    {K : Type v} [SmallCategory K] [IsCofiltered K]
    {G : K ⥤ P} {f₁ f₂ : Pro.mk F ⟶ Pro.mk G}
    (h : coneToPro I X F p ≫ mapPresented I F G f₁ =
      coneToPro I X F p ≫ mapPresented I F G f₂) :
    f₁ = f₂ :=
  (hp G).injective h

/-! ### Essential uniqueness of expansions and rudimentary expansions -/

private def expansionCompare {I : P ⥤ T} {X : T}
    {J₁ : Type v} [SmallCategory J₁] [IsCofiltered J₁]
    {F₁ : J₁ ⥤ P} {p₁ : (Functor.const J₁).obj X ⟶ F₁ ⋙ I}
    {J₂ : Type v} [SmallCategory J₂] [IsCofiltered J₂]
    {F₂ : J₂ ⥤ P} {p₂ : (Functor.const J₂).obj X ⟶ F₂ ⋙ I}
    (hp₁ : IsExpansion I X F₁ p₁) (_hp₂ : IsExpansion I X F₂ p₂) :
    Pro.mk F₁ ⟶ Pro.mk F₂ :=
  (hp₁.existsUnique F₂ (coneToPro I X F₂ p₂)).choose

private theorem expansionCompare_spec {I : P ⥤ T} {X : T}
    {J₁ : Type v} [SmallCategory J₁] [IsCofiltered J₁]
    {F₁ : J₁ ⥤ P} {p₁ : (Functor.const J₁).obj X ⟶ F₁ ⋙ I}
    {J₂ : Type v} [SmallCategory J₂] [IsCofiltered J₂]
    {F₂ : J₂ ⥤ P} {p₂ : (Functor.const J₂).obj X ⟶ F₂ ⋙ I}
    (hp₁ : IsExpansion I X F₁ p₁) (hp₂ : IsExpansion I X F₂ p₂) :
    coneToPro I X F₁ p₁ ≫ mapPresented I F₁ F₂ (expansionCompare hp₁ hp₂) =
      coneToPro I X F₂ p₂ :=
  (hp₁.existsUnique F₂ (coneToPro I X F₂ p₂)).choose_spec.1

private theorem expansionCompare_self {I : P ⥤ T} {X : T}
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {F : J ⥤ P} {p : (Functor.const J).obj X ⟶ F ⋙ I}
    (hp : IsExpansion I X F p) :
    expansionCompare hp hp = 𝟙 (Pro.mk F) :=
  hp.hom_ext <| by
    rw [expansionCompare_spec, mapPresented_id, Category.comp_id]

private theorem expansionCompare_trans {I : P ⥤ T} {X : T}
    {J₁ : Type v} [SmallCategory J₁] [IsCofiltered J₁]
    {F₁ : J₁ ⥤ P} {p₁ : (Functor.const J₁).obj X ⟶ F₁ ⋙ I}
    {J₂ : Type v} [SmallCategory J₂] [IsCofiltered J₂]
    {F₂ : J₂ ⥤ P} {p₂ : (Functor.const J₂).obj X ⟶ F₂ ⋙ I}
    {J₃ : Type v} [SmallCategory J₃] [IsCofiltered J₃]
    {F₃ : J₃ ⥤ P} {p₃ : (Functor.const J₃).obj X ⟶ F₃ ⋙ I}
    (hp₁ : IsExpansion I X F₁ p₁) (hp₂ : IsExpansion I X F₂ p₂) (hp₃ : IsExpansion I X F₃ p₃) :
    expansionCompare hp₁ hp₂ ≫ expansionCompare hp₂ hp₃ =
      expansionCompare hp₁ hp₃ :=
  hp₁.hom_ext <| by
    rw [mapPresented_comp, ← Category.assoc, expansionCompare_spec, expansionCompare_spec,
      expansionCompare_spec]

/-- Canonical isomorphism `Pro.mk F₁ ≅ Pro.mk F₂` between any two `I`-expansions of `X`. -/
def IsExpansion.uniqueIso {I : P ⥤ T} {X : T}
    {J₁ : Type v} [SmallCategory J₁] [IsCofiltered J₁]
    {F₁ : J₁ ⥤ P} {p₁ : (Functor.const J₁).obj X ⟶ F₁ ⋙ I}
    {J₂ : Type v} [SmallCategory J₂] [IsCofiltered J₂]
    {F₂ : J₂ ⥤ P} {p₂ : (Functor.const J₂).obj X ⟶ F₂ ⋙ I}
    (hp₁ : IsExpansion I X F₁ p₁) (hp₂ : IsExpansion I X F₂ p₂) :
    Pro.mk F₁ ≅ Pro.mk F₂ where
  hom := expansionCompare hp₁ hp₂
  inv := expansionCompare hp₂ hp₁
  hom_inv_id := by rw [expansionCompare_trans hp₁ hp₂ hp₁, expansionCompare_self]
  inv_hom_id := by rw [expansionCompare_trans hp₂ hp₁ hp₂, expansionCompare_self]

/-- Defining compatibility of `(hp₁.uniqueIso hp₂).hom` with the expansion cones. -/
@[reassoc (attr := simp), grind =]
theorem IsExpansion.coneToPro_comp_mapPresented_uniqueIso_hom {I : P ⥤ T} {X : T}
    {J₁ : Type v} [SmallCategory J₁] [IsCofiltered J₁]
    {F₁ : J₁ ⥤ P} {p₁ : (Functor.const J₁).obj X ⟶ F₁ ⋙ I}
    {J₂ : Type v} [SmallCategory J₂] [IsCofiltered J₂]
    {F₂ : J₂ ⥤ P} {p₂ : (Functor.const J₂).obj X ⟶ F₂ ⋙ I}
    (hp₁ : IsExpansion I X F₁ p₁) (hp₂ : IsExpansion I X F₂ p₂) :
    coneToPro I X F₁ p₁ ≫ mapPresented I F₁ F₂ (hp₁.uniqueIso hp₂).hom =
      coneToPro I X F₂ p₂ :=
  expansionCompare_spec hp₁ hp₂

/-- Defining compatibility of `(hp₁.uniqueIso hp₂).inv` with the expansion cones. -/
@[reassoc (attr := simp), grind =]
theorem IsExpansion.coneToPro_comp_mapPresented_uniqueIso_inv {I : P ⥤ T} {X : T}
    {J₁ : Type v} [SmallCategory J₁] [IsCofiltered J₁]
    {F₁ : J₁ ⥤ P} {p₁ : (Functor.const J₁).obj X ⟶ F₁ ⋙ I}
    {J₂ : Type v} [SmallCategory J₂] [IsCofiltered J₂]
    {F₂ : J₂ ⥤ P} {p₂ : (Functor.const J₂).obj X ⟶ F₂ ⋙ I}
    (hp₁ : IsExpansion I X F₁ p₁) (hp₂ : IsExpansion I X F₂ p₂) :
    coneToPro I X F₂ p₂ ≫ mapPresented I F₂ F₁ (hp₁.uniqueIso hp₂).inv =
      coneToPro I X F₁ p₁ :=
  expansionCompare_spec hp₂ hp₁

/-- Uniqueness of `(hp₁.uniqueIso hp₂).hom` among morphisms compatible with the expansion cones. -/
theorem IsExpansion.uniqueIso_hom_unique {I : P ⥤ T} {X : T}
    {J₁ : Type v} [SmallCategory J₁] [IsCofiltered J₁]
    {F₁ : J₁ ⥤ P} {p₁ : (Functor.const J₁).obj X ⟶ F₁ ⋙ I}
    {J₂ : Type v} [SmallCategory J₂] [IsCofiltered J₂]
    {F₂ : J₂ ⥤ P} {p₂ : (Functor.const J₂).obj X ⟶ F₂ ⋙ I}
    (hp₁ : IsExpansion I X F₁ p₁) (hp₂ : IsExpansion I X F₂ p₂)
    (f : Pro.mk F₁ ⟶ Pro.mk F₂)
    (hf : coneToPro I X F₁ p₁ ≫ mapPresented I F₁ F₂ f = coneToPro I X F₂ p₂) :
    f = (hp₁.uniqueIso hp₂).hom :=
  hp₁.hom_ext (hf.trans (hp₁.coneToPro_comp_mapPresented_uniqueIso_hom hp₂).symm)

/-- Identity cocycle law for `IsExpansion.uniqueIso`. -/
@[simp, grind =]
theorem IsExpansion.uniqueIso_self {I : P ⥤ T} {X : T}
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {F : J ⥤ P} {p : (Functor.const J).obj X ⟶ F ⋙ I}
    (hp : IsExpansion I X F p) :
    hp.uniqueIso hp = Iso.refl (Pro.mk F) := by
  apply Iso.ext
  exact expansionCompare_self hp

/-- Transitivity cocycle law for `IsExpansion.uniqueIso`. -/
@[simp, grind =]
theorem IsExpansion.uniqueIso_trans {I : P ⥤ T} {X : T}
    {J₁ : Type v} [SmallCategory J₁] [IsCofiltered J₁]
    {F₁ : J₁ ⥤ P} {p₁ : (Functor.const J₁).obj X ⟶ F₁ ⋙ I}
    {J₂ : Type v} [SmallCategory J₂] [IsCofiltered J₂]
    {F₂ : J₂ ⥤ P} {p₂ : (Functor.const J₂).obj X ⟶ F₂ ⋙ I}
    {J₃ : Type v} [SmallCategory J₃] [IsCofiltered J₃]
    {F₃ : J₃ ⥤ P} {p₃ : (Functor.const J₃).obj X ⟶ F₃ ⋙ I}
    (hp₁ : IsExpansion I X F₁ p₁) (hp₂ : IsExpansion I X F₂ p₂) (hp₃ : IsExpansion I X F₃ p₃) :
    hp₁.uniqueIso hp₂ ≪≫ hp₂.uniqueIso hp₃ = hp₁.uniqueIso hp₃ := by
  apply Iso.ext
  exact expansionCompare_trans hp₁ hp₂ hp₃

/-- The identity cone over the single-stage constant diagram `(Functor.const (AsSmall.{v}
(Discrete PUnit))).obj P₀`. -/
@[expose]
def rudimentaryCone (I : P ⥤ T) (P₀ : P) :
    (Functor.const (AsSmall.{v} (Discrete PUnit))).obj (I.obj P₀) ⟶
      (Functor.const (AsSmall.{v} (Discrete PUnit))).obj P₀ ⋙ I where
  app _ := 𝟙 (I.obj P₀)
  naturality _ _ _ := by simp

/-- Each component of `rudimentaryCone I P₀` is the identity `𝟙 (I.obj P₀)`. -/
@[simp, grind =]
theorem rudimentaryCone_app (I : P ⥤ T) (P₀ : P) (k : AsSmall.{v} (Discrete PUnit)) :
    (rudimentaryCone I P₀).app k = 𝟙 (I.obj P₀) :=
  rfl

/-- When `I : P ⥤ T` is full and faithful, every object `I.obj P₀` admits the rudimentary
single-stage `I`-expansion over `AsSmall.{v} (Discrete PUnit)`. -/
theorem IsExpansion.rudimentary (I : P ⥤ T) [I.Full] [I.Faithful] (P₀ : P) :
    IsExpansion I (I.obj P₀)
      ((Functor.const (AsSmall.{v} (Discrete PUnit))).obj P₀)
      (rudimentaryCone I P₀) := by
  rw [isExpansion_iff_approx]
  refine ⟨fun Q h ↦ ⟨AsSmall.up.obj ⟨PUnit.unit⟩, I.preimage h, by simp⟩,
    fun Q _ f₁ f₂ hf ↦ ⟨AsSmall.up.obj ⟨PUnit.unit⟩, 𝟙 _, ?_⟩⟩
  rw [rudimentaryCone_app] at hf
  dsimp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map] at hf ⊢
  rw [Category.id_comp, Category.id_comp] at hf
  rw [Category.id_comp, Category.id_comp]
  exact I.map_injective hf

end Expansion

/-! ### Mardešić–Segal dense functors and the abstract shape category -/

section Shape

variable {P : Type u₁} [Category.{v} P] {T : Type u₂} [Category.{v} T]

/-- A functor `I : P ⥤ T` is dense in the sense of Mardešić–Segal (pro-dense) if every object
`X : T` admits at least one `I`-expansion. -/
@[expose]
def IsDenseFunctor (I : P ⥤ T) : Prop :=
  ∀ X : T, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsCofiltered J)
    (F : J ⥤ P) (p : (Functor.const J).obj X ⟶ F ⋙ I), IsExpansion I X F p

/-- Chosen cofiltered indexing category of a reference `I`-expansion for `X : T`. -/
@[expose]
def ShapeCategory.idx {I : P ⥤ T} (hI : IsDenseFunctor I) (X : T) : Type v :=
  (hI X).choose

/-- Small category structure on `ShapeCategory.idx hI X`. -/
instance instSmallCategoryShapeCategoryIdx {I : P ⥤ T} (hI : IsDenseFunctor I) (X : T) :
    SmallCategory (ShapeCategory.idx hI X) :=
  (hI X).choose_spec.choose

/-- Cofilteredness of `ShapeCategory.idx hI X`. -/
instance instIsCofilteredShapeCategoryIdx {I : P ⥤ T} (hI : IsDenseFunctor I) (X : T) :
    IsCofiltered (ShapeCategory.idx hI X) :=
  (hI X).choose_spec.choose_spec.choose

/-- Chosen inverse system `ShapeCategory.idx hI X ⥤ P` of a reference `I`-expansion for `X : T`. -/
@[expose]
def ShapeCategory.diagram {I : P ⥤ T} (hI : IsDenseFunctor I) (X : T) :
    ShapeCategory.idx hI X ⥤ P :=
  (hI X).choose_spec.choose_spec.choose_spec.choose

/-- Chosen expansion cone for `X : T` over `ShapeCategory.diagram hI X`. -/
@[expose]
def ShapeCategory.cone {I : P ⥤ T} (hI : IsDenseFunctor I) (X : T) :
    (Functor.const (ShapeCategory.idx hI X)).obj X ⟶ ShapeCategory.diagram hI X ⋙ I :=
  (hI X).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Proof that `(ShapeCategory.diagram hI X, ShapeCategory.cone hI X)` is an `I`-expansion
of `X`. -/
theorem ShapeCategory.isExpansion {I : P ⥤ T} (hI : IsDenseFunctor I) (X : T) :
    IsExpansion I X (ShapeCategory.diagram hI X) (ShapeCategory.cone hI X) :=
  (hI X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- The abstract shape category associated to a Mardešić–Segal dense functor `I : P ⥤ T`.
Its objects wrap objects `X : T`, and morphisms `ShapeCategory.of X ⟶ ShapeCategory.of Y` are
pro-morphisms between `I`-expansions of `X` and `Y`. -/
@[ext]
structure ShapeCategory {I : P ⥤ T} (hI : IsDenseFunctor I) : Type u₂ where
  of ::
  /-- The underlying object in `T`. -/
  as : T

instance instCategoryShapeCategory {I : P ⥤ T} (hI : IsDenseFunctor I) :
    Category.{v} (ShapeCategory hI) where
  Hom X Y := Pro.mk (ShapeCategory.diagram hI X.as) ⟶ Pro.mk (ShapeCategory.diagram hI Y.as)
  id X := 𝟙 (Pro.mk (ShapeCategory.diagram hI X.as))
  comp f g := f ≫ g

/-- Lift a morphism `u : X ⟶ Y` in `T` to a pro-morphism between the chosen reference
`I`-expansions of `X` and `Y`. -/
@[expose]
def ShapeCategory.liftMap {I : P ⥤ T} (hI : IsDenseFunctor I) {X Y : T} (u : X ⟶ Y) :
    Pro.mk (ShapeCategory.diagram hI X) ⟶ Pro.mk (ShapeCategory.diagram hI Y) :=
  (IsExpansion.existsUnique (ShapeCategory.isExpansion hI X) (ShapeCategory.diagram hI Y)
    (Pro.const.map u ≫
      coneToPro I Y (ShapeCategory.diagram hI Y) (ShapeCategory.cone hI Y))).choose

private theorem liftMap_spec {I : P ⥤ T} (hI : IsDenseFunctor I) {X Y : T} (u : X ⟶ Y) :
    coneToPro I X (ShapeCategory.diagram hI X) (ShapeCategory.cone hI X) ≫
        mapPresented I (ShapeCategory.diagram hI X) (ShapeCategory.diagram hI Y)
          (ShapeCategory.liftMap hI u) =
      Pro.const.map u ≫ coneToPro I Y (ShapeCategory.diagram hI Y) (ShapeCategory.cone hI Y) :=
  (IsExpansion.existsUnique (ShapeCategory.isExpansion hI X) (ShapeCategory.diagram hI Y)
    (Pro.const.map u ≫
      coneToPro I Y (ShapeCategory.diagram hI Y) (ShapeCategory.cone hI Y))).choose_spec.1

/-- `ShapeCategory.liftMap` preserves identity morphisms. -/
@[simp, grind =]
theorem ShapeCategory.liftMap_id {I : P ⥤ T} (hI : IsDenseFunctor I) (X : T) :
    ShapeCategory.liftMap hI (𝟙 X) = 𝟙 (Pro.mk (ShapeCategory.diagram hI X)) :=
  IsExpansion.hom_ext (ShapeCategory.isExpansion hI X) <| by
    rw [liftMap_spec, mapPresented_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]

/-- `ShapeCategory.liftMap` preserves composition. -/
@[simp, grind =]
theorem ShapeCategory.liftMap_comp {I : P ⥤ T} (hI : IsDenseFunctor I) {X Y Z : T}
    (u : X ⟶ Y) (v : Y ⟶ Z) :
    ShapeCategory.liftMap hI (u ≫ v) =
      ShapeCategory.liftMap hI u ≫ ShapeCategory.liftMap hI v :=
  IsExpansion.hom_ext (ShapeCategory.isExpansion hI X) <| by
    rw [liftMap_spec, mapPresented_comp, ← Category.assoc, liftMap_spec,
      Category.assoc, liftMap_spec, CategoryTheory.Functor.map_comp, Category.assoc]

/-- The canonical shape functor `T ⥤ ShapeCategory hI` induced by a Mardešić–Segal dense functor
`I : P ⥤ T`. -/
@[expose]
def shapeFunctor {I : P ⥤ T} (hI : IsDenseFunctor I) : T ⥤ ShapeCategory hI where
  obj X := ShapeCategory.of X
  map u := ShapeCategory.liftMap hI u
  map_id X := ShapeCategory.liftMap_id hI X
  map_comp u v := ShapeCategory.liftMap_comp hI u v

/-- Canonical identification of shape morphisms `ShapeCategory.of X ⟶ ShapeCategory.of Y` with
pro-morphisms `Pro.mk F_X ⟶ Pro.mk F_Y` for arbitrary `I`-expansions `(F_X, p_X)` of `X` and
`(F_Y, p_Y)` of `Y`. -/
def shapeHomEquiv {I : P ⥤ T} (hI : IsDenseFunctor I) {X Y : T}
    {J_X : Type v} [SmallCategory J_X] [IsCofiltered J_X]
    {F_X : J_X ⥤ P} {p_X : (Functor.const J_X).obj X ⟶ F_X ⋙ I}
    {J_Y : Type v} [SmallCategory J_Y] [IsCofiltered J_Y]
    {F_Y : J_Y ⥤ P} {p_Y : (Functor.const J_Y).obj Y ⟶ F_Y ⋙ I}
    (hp_X : IsExpansion I X F_X p_X) (hp_Y : IsExpansion I Y F_Y p_Y) :
    (ShapeCategory.of (hI := hI) X ⟶ ShapeCategory.of (hI := hI) Y) ≃
      (Pro.mk F_X ⟶ Pro.mk F_Y) :=
  Iso.homCongr (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI X) hp_X)
    (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI Y) hp_Y)

/-- `shapeHomEquiv` sends the identity shape morphism to `𝟙 (Pro.mk F_X)`. -/
@[simp, grind =]
theorem shapeHomEquiv_id {I : P ⥤ T} (hI : IsDenseFunctor I) {X : T}
    {J_X : Type v} [SmallCategory J_X] [IsCofiltered J_X]
    {F_X : J_X ⥤ P} {p_X : (Functor.const J_X).obj X ⟶ F_X ⋙ I}
    (hp_X : IsExpansion I X F_X p_X) :
    shapeHomEquiv hI hp_X hp_X (𝟙 (ShapeCategory.of (hI := hI) X)) = 𝟙 (Pro.mk F_X) := by
  change (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI X) hp_X).inv ≫
      𝟙 (Pro.mk (ShapeCategory.diagram hI X)) ≫
        (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI X) hp_X).hom = 𝟙 (Pro.mk F_X)
  simp

/-- `shapeHomEquiv` respects composition of shape morphisms. -/
theorem shapeHomEquiv_comp {I : P ⥤ T} (hI : IsDenseFunctor I) {X Y Z : T}
    {J_X : Type v} [SmallCategory J_X] [IsCofiltered J_X]
    {F_X : J_X ⥤ P} {p_X : (Functor.const J_X).obj X ⟶ F_X ⋙ I}
    {J_Y : Type v} [SmallCategory J_Y] [IsCofiltered J_Y]
    {F_Y : J_Y ⥤ P} {p_Y : (Functor.const J_Y).obj Y ⟶ F_Y ⋙ I}
    {J_Z : Type v} [SmallCategory J_Z] [IsCofiltered J_Z]
    {F_Z : J_Z ⥤ P} {p_Z : (Functor.const J_Z).obj Z ⟶ F_Z ⋙ I}
    (hp_X : IsExpansion I X F_X p_X) (hp_Y : IsExpansion I Y F_Y p_Y)
    (hp_Z : IsExpansion I Z F_Z p_Z)
    (f : ShapeCategory.of (hI := hI) X ⟶ ShapeCategory.of (hI := hI) Y)
    (g : ShapeCategory.of (hI := hI) Y ⟶ ShapeCategory.of (hI := hI) Z) :
    shapeHomEquiv hI hp_X hp_Z (f ≫ g) =
      shapeHomEquiv hI hp_X hp_Y f ≫ shapeHomEquiv hI hp_Y hp_Z g := by
  change (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI X) hp_X).inv ≫ (f ≫ g) ≫
      (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI Z) hp_Z).hom =
    ((IsExpansion.uniqueIso (ShapeCategory.isExpansion hI X) hp_X).inv ≫ f ≫
      (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI Y) hp_Y).hom) ≫
    ((IsExpansion.uniqueIso (ShapeCategory.isExpansion hI Y) hp_Y).inv ≫ g ≫
      (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI Z) hp_Z).hom)
  simp [Category.assoc]

/-- Under `shapeHomEquiv`, `(shapeFunctor hI).map u` is the unique morphism `Pro.mk F_X ⟶
Pro.mk F_Y` satisfying `coneToPro I X F_X p_X ≫ mapPresented I F_X F_Y g = Pro.const.map u ≫
coneToPro I Y F_Y p_Y`. -/
theorem shapeHomEquiv_shapeFunctor_map {I : P ⥤ T} (hI : IsDenseFunctor I) {X Y : T}
    {J_X : Type v} [SmallCategory J_X] [IsCofiltered J_X]
    {F_X : J_X ⥤ P} {p_X : (Functor.const J_X).obj X ⟶ F_X ⋙ I}
    {J_Y : Type v} [SmallCategory J_Y] [IsCofiltered J_Y]
    {F_Y : J_Y ⥤ P} {p_Y : (Functor.const J_Y).obj Y ⟶ F_Y ⋙ I}
    (hp_X : IsExpansion I X F_X p_X) (hp_Y : IsExpansion I Y F_Y p_Y)
    (u : X ⟶ Y) :
    coneToPro I X F_X p_X ≫
        mapPresented I F_X F_Y (shapeHomEquiv hI hp_X hp_Y ((shapeFunctor hI).map u)) =
      Pro.const.map u ≫ coneToPro I Y F_Y p_Y := by
  change coneToPro I X F_X p_X ≫
      mapPresented I F_X F_Y
        ((IsExpansion.uniqueIso (ShapeCategory.isExpansion hI X) hp_X).inv ≫
          ShapeCategory.liftMap hI u ≫
          (IsExpansion.uniqueIso (ShapeCategory.isExpansion hI Y) hp_Y).hom) =
    Pro.const.map u ≫ coneToPro I Y F_Y p_Y
  rw [mapPresented_comp, mapPresented_comp, ← Category.assoc,
    IsExpansion.coneToPro_comp_mapPresented_uniqueIso_inv (ShapeCategory.isExpansion hI X) hp_X,
    reassoc_of% (liftMap_spec hI u),
    IsExpansion.coneToPro_comp_mapPresented_uniqueIso_hom (ShapeCategory.isExpansion hI Y) hp_Y]

/-- When `I : P ⥤ T` is full, faithful, and Mardešić–Segal dense, the composite functor
`I ⋙ shapeFunctor hI : P ⥤ ShapeCategory hI` is fully faithful. -/
def shapeFunctorCompFullyFaithful {I : P ⥤ T} (hI : IsDenseFunctor I) [I.Full] [I.Faithful] :
    (I ⋙ shapeFunctor hI).FullyFaithful :=
  let eqv (P₁ P₂ : P) :
      (P₁ ⟶ P₂) ≃ ((I ⋙ shapeFunctor hI).obj P₁ ⟶ (I ⋙ shapeFunctor hI).obj P₂) :=
    Pro.const.fullyFaithful.homEquiv.trans <|
      (Iso.homCongr (Pro.mkConstIso (I := RudimentaryIdx.{v}) P₁).symm
        (Pro.mkConstIso (I := RudimentaryIdx.{v}) P₂).symm).trans <|
      (shapeHomEquiv hI (IsExpansion.rudimentary I P₁) (IsExpansion.rudimentary I P₂)).symm
  have heqv (P₁ P₂ : P) (a : P₁ ⟶ P₂) :
      (I ⋙ shapeFunctor hI).map a = eqv P₁ P₂ a := by
    dsimp only [Functor.comp_obj, Functor.comp_map, eqv]
    apply (shapeHomEquiv hI (IsExpansion.rudimentary I P₁) (IsExpansion.rudimentary I P₂)).injective
    have heqv_apply : eqv P₁ P₂ a =
        (shapeHomEquiv hI (IsExpansion.rudimentary I P₁) (IsExpansion.rudimentary I P₂)).symm
          ((Pro.mkConstIso (I := RudimentaryIdx.{v}) P₁).hom ≫ Pro.const.map a ≫
            (Pro.mkConstIso (I := RudimentaryIdx.{v}) P₂).inv) := rfl
    rw [heqv_apply, Equiv.apply_symm_apply]
    apply IsExpansion.hom_ext (IsExpansion.rudimentary I P₁)
    rw [shapeHomEquiv_shapeFunctor_map hI (IsExpansion.rudimentary I P₁)
      (IsExpansion.rudimentary I P₂) (I.map a)]
    let C₁ := (Functor.const RudimentaryIdx.{v}).obj P₁
    let C₂ := (Functor.const RudimentaryIdx.{v}).obj P₂
    have : IsIso (Pro.π (C₂ ⋙ I) rudimentaryStar) := isIso_π_const_comp I P₂
    rw [← cancel_mono (Pro.π (C₂ ⋙ I) rudimentaryStar), Category.assoc, Category.assoc]
    have hstage :
        ((Pro.mkConstIso (I := RudimentaryIdx.{v}) P₁).hom ≫ Pro.const.map a ≫
          (Pro.mkConstIso (I := RudimentaryIdx.{v}) P₂).inv) ≫ Pro.π C₂ rudimentaryStar =
        Pro.π C₁ rudimentaryStar ≫ Pro.const.map a := by
      simp [C₁, C₂, Pro.π_const]
    rw [mapPresented_stage_comp_π I C₁ C₂ hstage, coneToPro_comp_π_assoc,
      coneToPro_comp_π, ← Functor.map_comp, ← Functor.map_comp]
    simp [C₁, C₂]
  { preimage := fun f ↦ (eqv _ _).symm f
    map_preimage := fun f ↦ by
      rw [heqv, Equiv.apply_symm_apply]
    preimage_map := fun a ↦ by
      rw [heqv, Equiv.symm_apply_apply] }

end Shape

end PaperLib.CategoryTheory.Pro
