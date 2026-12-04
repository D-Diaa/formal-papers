/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.KleisliTriple
public import PaperLib.CategoryTheory.Adjunction.UniversalArrow
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Eilenberg–Moore Algebras for Kleisli Triples

This module develops Eilenberg–Moore algebras `PaperLib.CategoryTheory.KleisliTriple.Algebra` for
an arbitrary Kleisli triple `S : CategoryTheory.KleisliTriple C` on a category `C`, constructs the
free–forgetful adjunction `free S ⊣ forget S` from pointwise universal arrows via
`CategoryTheory.UniversalArrow`, establishes the strict isomorphism of categories over `C` between
`Algebra S` and `S.toMonad.Algebra`, provides extensionality (`ext`, `ext_of_obj_eq`) and
explicit unfolding lemmas for `toMonad` and `ofMonad`, and records concrete `Option` algebra and
universal-arrow separation witnesses built on `ofTypeMonad Option`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.CategoryTheory.KleisliTriple.Algebra`,
  `PaperLib.CategoryTheory.KleisliTriple.Algebra.Hom`,
  `PaperLib.CategoryTheory.KleisliTriple.Algebra.instCategory`,
  `PaperLib.CategoryTheory.KleisliTriple.Algebra.isoMk`: Eilenberg–Moore algebras for `S`,
  homomorphisms, category structure, and isomorphism constructor.
- `PaperLib.CategoryTheory.KleisliTriple.forget`,
  `PaperLib.CategoryTheory.KleisliTriple.freeObj`,
  `PaperLib.CategoryTheory.KleisliTriple.freeExtendHom`,
  `PaperLib.CategoryTheory.KleisliTriple.freeUniversalArrow`,
  `PaperLib.CategoryTheory.KleisliTriple.free`,
  `PaperLib.CategoryTheory.KleisliTriple.adjunction`: faithful forgetful functor, free
  `S`-algebras, pointwise universal arrows, free functor, and free–forgetful adjunction.
- `PaperLib.CategoryTheory.KleisliTriple.algebraToMonadAlgebra`,
  `PaperLib.CategoryTheory.KleisliTriple.monadAlgebraToAlgebra`,
  `PaperLib.CategoryTheory.KleisliTriple.algebraEquivMonadAlgebra`,
  `PaperLib.CategoryTheory.KleisliTriple.algebraCatIsoMonadAlgebra`: comparison functors,
  equivalence, and strict isomorphism in `Cat` between `Algebra S` and `S.toMonad.Algebra`.
- `PaperLib.CategoryTheory.KleisliTriple.optionPointedAlgebra`,
  `PaperLib.CategoryTheory.KleisliTriple.natZeroOptionAlgebra`,
  `PaperLib.CategoryTheory.KleisliTriple.natOneOptionAlgebra`: concrete `Option`-monad algebras
  from pointed types.

## Main results

- `PaperLib.CategoryTheory.KleisliTriple.ext`,
  `PaperLib.CategoryTheory.KleisliTriple.ext_of_obj_eq`,
  `PaperLib.CategoryTheory.KleisliTriple.toMonad_obj`,
  `PaperLib.CategoryTheory.KleisliTriple.toMonad_map`,
  `PaperLib.CategoryTheory.KleisliTriple.toMonad_eta_app`,
  `PaperLib.CategoryTheory.KleisliTriple.toMonad_mu_app`,
  `PaperLib.CategoryTheory.KleisliTriple.ofMonad_obj`,
  `PaperLib.CategoryTheory.KleisliTriple.ofMonad_eta`,
  `PaperLib.CategoryTheory.KleisliTriple.ofMonad_lift`: extensionality for `KleisliTriple C` and
  explicit unfolding identities for the monad–Kleisli-triple translations.
- `PaperLib.CategoryTheory.KleisliTriple.Algebra.ext`,
  `PaperLib.CategoryTheory.KleisliTriple.Algebra.hom_ext`,
  `PaperLib.CategoryTheory.KleisliTriple.instFaithfulForget`,
  `PaperLib.CategoryTheory.KleisliTriple.instReflectsIsomorphismsForget`,
  `PaperLib.CategoryTheory.KleisliTriple.adjunction_toMonad`: algebra extensionality, properties
  of the forgetful functor, and strict recovery of `S.toMonad` from `adjunction S`.
- `PaperLib.CategoryTheory.KleisliTriple.algebraToMonadAlgebra_comp_forget`,
  `PaperLib.CategoryTheory.KleisliTriple.monadAlgebraToAlgebra_comp_forget`,
  `PaperLib.CategoryTheory.KleisliTriple.algebraToMonadAlgebra_comp_inv`,
  `PaperLib.CategoryTheory.KleisliTriple.monadAlgebraToAlgebra_comp_hom`: strict commutation over
  `C` and mutual inverse identities between `Algebra S` and `S.toMonad.Algebra`.
- `PaperLib.CategoryTheory.KleisliTriple.optionPointedAlgebra_injective`,
  `PaperLib.CategoryTheory.KleisliTriple.natZeroOptionAlgebra_ne_natOneOptionAlgebra`,
  `PaperLib.CategoryTheory.KleisliTriple.freeUniversalArrow_option_bool_ne_id`,
  `PaperLib.CategoryTheory.KleisliTriple.freeUniversalArrow_option_bool_natOne_fac`: separation and
  factorization witnesses on `Option`.

## References

- S. Eilenberg and J. C. Moore, *Adjoint functors and triples*, Illinois J. Math. **9** (1965),
  381–398, `doi:10.1215/ijm/1256068141`.
- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, 1971, `doi:10.1007/978-1-4612-9839-7`.
- E. G. Manes, *Algebraic Theories*, Graduate Texts in Mathematics **26**, Springer-Verlag, 1976,
  `doi:10.1007/978-1-4612-9860-1`.
-/

public section

open CategoryTheory
open CategoryTheory.KleisliTriple

namespace PaperLib

universe v u

namespace CategoryTheory.KleisliTriple

section ExtAndTranslations

variable {C : Type u} [Category.{v} C]

/-- Two Kleisli triples on `C` are equal if their object maps agree and their `η` and `lift`
families are heterogeneously equal. -/
theorem ext {S₁ S₂ : KleisliTriple C} (h_obj : S₁.obj = S₂.obj)
    (h_η : ∀ X : C, HEq (S₁.η X) (S₂.η X))
    (h_lift : ∀ {X Y : C} (f : X ⟶ S₁.obj Y) (f' : X ⟶ S₂.obj Y),
      HEq f f' → HEq (S₁.lift f) (S₂.lift f')) : S₁ = S₂ := by
  cases S₁ with | mk o₁ η₁ l₁ _ _ _ =>
  cases S₂ with | mk o₂ η₂ l₂ _ _ _ =>
  dsimp at h_obj
  subst h_obj
  have hη : η₁ = η₂ := funext fun X ↦ eq_of_heq (h_η X)
  have hl : @l₁ = @l₂ := funext fun _ ↦ funext fun _ ↦ funext fun f ↦
    eq_of_heq (h_lift f f HEq.rfl)
  subst hη hl
  rfl

/-- Extensionality for `KleisliTriple C` expressed via `eqToHom` along pointwise object
equalities `∀ X, S₁.obj X = S₂.obj X`. -/
theorem ext_of_obj_eq {S₁ S₂ : KleisliTriple C} (h_obj : ∀ X : C, S₁.obj X = S₂.obj X)
    (h_η : ∀ X : C, S₁.η X ≫ eqToHom (h_obj X) = S₂.η X)
    (h_lift : ∀ {X Y : C} (f : X ⟶ S₁.obj Y),
      S₁.lift f ≫ eqToHom (h_obj Y) = eqToHom (h_obj X) ≫ S₂.lift (f ≫ eqToHom (h_obj Y))) :
    S₁ = S₂ := by
  cases S₁ with | mk o₁ η₁ l₁ _ _ _ =>
  cases S₂ with | mk o₂ η₂ l₂ _ _ _ =>
  have ho : o₁ = o₂ := funext h_obj
  dsimp at h_η h_lift ⊢
  subst ho
  refine ext rfl (fun X ↦ heq_of_eq (by simpa using h_η X)) fun {X Y} f f' hf ↦ ?_
  have hff' : f = f' := eq_of_heq hf
  subst hff'
  exact heq_of_eq (by simpa using h_lift f)

/-- Object action of `S.toMonad`. -/
lemma toMonad_obj (S : KleisliTriple C) (X : C) : S.toMonad.obj X = S.obj X := rfl

/-- Morphism action of `S.toMonad`. -/
lemma toMonad_map (S : KleisliTriple C) {X Y : C} (f : X ⟶ Y) :
    S.toMonad.map f = S.map f := rfl

/-- Unit component of `S.toMonad` at `X : C`. -/
lemma toMonad_eta_app (S : KleisliTriple C) (X : C) : S.toMonad.η.app X = S.η X := rfl

/-- Multiplication component of `S.toMonad` at `X : C`. -/
lemma toMonad_mu_app (S : KleisliTriple C) (X : C) : S.toMonad.μ.app X = S.μ X := rfl

/-- Object map of `KleisliTriple.ofMonad T`. -/
lemma ofMonad_obj (T : Monad C) (X : C) : (ofMonad T).obj X = T.obj X := rfl

/-- Unit family of `KleisliTriple.ofMonad T`. -/
lemma ofMonad_eta (T : Monad C) (X : C) : (ofMonad T).η X = T.η.app X := rfl

/-- Kleisli extension of `KleisliTriple.ofMonad T`. -/
lemma ofMonad_lift (T : Monad C) {X Y : C} (f : X ⟶ T.obj Y) :
    (ofMonad T).lift f = T.map f ≫ T.μ.app Y := rfl

end ExtAndTranslations

section Algebras

variable {C : Type u} [Category.{v} C]

/-- An Eilenberg–Moore algebra for a Kleisli triple `S : KleisliTriple C`: a carrier object
`A : C` equipped with an extension map `extend : (X ⟶ A) → (S.obj X ⟶ A)` satisfying unit and
associativity coherence. -/
structure Algebra (S : KleisliTriple C) : Type max u v where
  /-- The underlying object in `C` of the algebra. -/
  A : C
  /-- The extension operation taking `a : X ⟶ A` to `S.obj X ⟶ A`. -/
  extend {X : C} (a : X ⟶ A) : S.obj X ⟶ A
  /-- Precomposing `extend a` with `S.η X` recovers `a`. -/
  η_comp_extend {X : C} (a : X ⟶ A) : S.η X ≫ extend a = a := by cat_disch
  /-- Compatibility of algebra extension with Kleisli-triple associativity. -/
  extend_comp_extend {X Y : C} (h : X ⟶ S.obj Y) (b : Y ⟶ A) :
    S.lift h ≫ extend b = extend (h ≫ extend b) := by cat_disch

attribute [reassoc (attr := simp), grind =] Algebra.η_comp_extend Algebra.extend_comp_extend

namespace Algebra

/-- Two algebras for `S` are equal when their carrier objects are equal and their `extend`
operations commute with `eqToHom`. -/
@[ext (iff := false)]
theorem ext {S : KleisliTriple C} {M N : Algebra S} (hA : M.A = N.A)
    (h_extend : ∀ {X : C} (a : X ⟶ M.A), M.extend a ≫ eqToHom hA = N.extend (a ≫ eqToHom hA)) :
    M = N := by
  cases M with | mk MA Me _ _ =>
  cases N with | mk NA Ne _ _ =>
  dsimp at hA
  subst hA
  have he : @Me = @Ne := funext fun _ ↦ funext fun a ↦ by simpa using h_extend a
  subst he
  rfl

/-- A morphism of `S`-algebras `M ⟶ N` is a morphism `f : M.A ⟶ N.A` in `C` commuting with
`extend`. -/
@[ext]
structure Hom {S : KleisliTriple C} (M N : Algebra S) where
  /-- The underlying morphism `M.A ⟶ N.A` in `C`. -/
  f : M.A ⟶ N.A
  /-- Compatibility with the extension operations of `M` and `N`. -/
  extend_comp {X : C} (a : X ⟶ M.A) : M.extend a ≫ f = N.extend (a ≫ f) := by cat_disch

attribute [reassoc (attr := simp), grind =] Hom.extend_comp

/-- Category structure on `Algebra S`. -/
instance instCategory (S : KleisliTriple C) : Category (Algebra S) where
  Hom M N := Hom M N
  id M := { f := 𝟙 M.A }
  comp {M N P} p q :=
    { f := p.f ≫ q.f
      extend_comp := fun {X} a ↦ by
        rw [← Category.assoc, p.extend_comp, q.extend_comp, Category.assoc] }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Extensionality for morphisms in `Algebra S` via their underlying morphisms in `C`. -/
@[ext]
theorem hom_ext {S : KleisliTriple C} {M N : Algebra S} {p q : M ⟶ N} (h : p.f = q.f) :
    p = q :=
  Hom.ext h

/-- Underlying morphism of the identity algebra homomorphism. -/
@[simp, grind =]
lemma id_f {S : KleisliTriple C} (M : Algebra S) : (𝟙 M : M ⟶ M).f = 𝟙 M.A := rfl

/-- Underlying morphism of a composition of algebra homomorphisms. -/
@[simp, grind =]
lemma comp_f {S : KleisliTriple C} {M N P : Algebra S} (p : M ⟶ N) (q : N ⟶ P) :
    (p ≫ q).f = p.f ≫ q.f := rfl

/-- Underlying morphism of `eqToHom` in `Algebra S`. -/
@[simp]
lemma eqToHom_f {S : KleisliTriple C} {M N : Algebra S} (h : M = N) :
    (eqToHom h).f = eqToHom (congrArg Algebra.A h) := by
  subst h
  rfl

/-- Construct an isomorphism in `Algebra S` from an isomorphism of carriers commuting with
`extend`. -/
@[expose, simps]
def isoMk {S : KleisliTriple C} {M N : Algebra S} (e : M.A ≅ N.A)
    (w : ∀ {X : C} (a : X ⟶ M.A), M.extend a ≫ e.hom = N.extend (a ≫ e.hom) := by cat_disch) :
    M ≅ N where
  hom := { f := e.hom, extend_comp := w }
  inv :=
    { f := e.inv
      extend_comp := fun {X} a ↦ by
        rw [Iso.comp_inv_eq, w (a ≫ e.inv), Category.assoc, e.inv_hom_id, Category.comp_id] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

attribute [grind =] isoMk_hom_f isoMk_inv_f

end Algebra

/-- The forgetful functor `Algebra S ⥤ C` sending an `S`-algebra to its carrier object. -/
@[expose, implicit_reducible, simps]
def forget (S : KleisliTriple C) : Algebra S ⥤ C where
  obj N := N.A
  map q := q.f

attribute [grind =] forget_obj forget_map

/-- Definitional unfolding of `PaperLib.CategoryTheory.KleisliTriple.forget`. -/
lemma forget_def (S : KleisliTriple C) :
    forget S = { obj := fun N ↦ N.A, map := fun q ↦ q.f } :=
  rfl

/-- The forgetful functor `forget S` is faithful. -/
instance instFaithfulForget (S : KleisliTriple C) : (forget S).Faithful where
  map_injective h := Algebra.hom_ext h

/-- The forgetful functor `forget S` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget (S : KleisliTriple C) :
    (forget S).ReflectsIsomorphisms where
  reflects {_ _} q hq := by
    have : IsIso q.f := hq
    exact
      ⟨⟨{ f := inv q.f
          extend_comp := fun a ↦ by
            rw [IsIso.comp_inv_eq, q.extend_comp (a ≫ inv q.f), Category.assoc,
              IsIso.inv_hom_id, Category.comp_id] },
        by ext; simp, by ext; simp⟩⟩

/-- The free `S`-algebra on an object `X : C`, with carrier `S.obj X` and extension `S.lift`. -/
@[expose, implicit_reducible, simps]
def freeObj (S : KleisliTriple C) (X : C) : Algebra S where
  A := S.obj X
  extend := S.lift
  η_comp_extend := S.η_comp_lift
  extend_comp_extend := S.lift_comp_lift

attribute [grind =] freeObj_A freeObj_extend

/-- The canonical mediating algebra morphism `freeObj S X ⟶ N` induced by `v : X ⟶ N.A`. -/
@[expose, simps]
def freeExtendHom (S : KleisliTriple C) {X : C} (N : Algebra S) (v : X ⟶ N.A) :
    freeObj S X ⟶ N where
  f := N.extend v
  extend_comp {Y} a := by simp

attribute [grind =] freeExtendHom_f

/-- Pointwise universal arrow from `X : C` to `forget S`, represented by `freeObj S X` and
`S.η X`. -/
@[expose, implicit_reducible, simps obj hom desc]
def freeUniversalArrow (S : KleisliTriple C) (X : C) : UniversalArrow X (forget S) where
  obj := freeObj S X
  hom := S.η X
  desc {N} v := freeExtendHom S N v
  fac {N} v := N.η_comp_extend v
  uniq {N} v q hq := by
    ext
    simp only [forget_map] at hq
    simpa [hq] using q.extend_comp (S.η X)

attribute [grind =] freeUniversalArrow_obj freeUniversalArrow_hom freeUniversalArrow_desc

/-- Definitional unfolding of `PaperLib.CategoryTheory.KleisliTriple.freeUniversalArrow`. -/
lemma freeUniversalArrow_def (S : KleisliTriple C) (X : C) :
    freeUniversalArrow S X =
      { obj := freeObj S X
        hom := S.η X
        desc := fun {N} v ↦ freeExtendHom S N v
        fac := (freeUniversalArrow S X).fac
        uniq := (freeUniversalArrow S X).uniq } :=
  rfl

/-- The free functor `C ⥤ Algebra S` induced by the pointwise universal arrows
`freeUniversalArrow S`. -/
@[expose, implicit_reducible]
def free (S : KleisliTriple C) : C ⥤ Algebra S :=
  UniversalArrow.leftAdjoint (freeUniversalArrow S)

/-- Definitional unfolding of `PaperLib.CategoryTheory.KleisliTriple.free`. -/
lemma free_def (S : KleisliTriple C) :
    free S = UniversalArrow.leftAdjoint (freeUniversalArrow S) := rfl

/-- Object action of `free S`. -/
@[simp, grind =]
lemma free_obj (S : KleisliTriple C) (X : C) : (free S).obj X = freeObj S X := rfl

/-- Morphism action of `free S`. -/
@[simp, grind =]
lemma free_map (S : KleisliTriple C) {X Y : C} (f : X ⟶ Y) :
    (free S).map f = freeExtendHom S (freeObj S Y) (f ≫ S.η Y) := by
  dsimp only [free]
  rw [UniversalArrow.leftAdjoint_map]
  rfl

/-- The free–forgetful adjunction `free S ⊣ forget S` induced by `freeUniversalArrow S`. -/
@[expose, implicit_reducible]
def adjunction (S : KleisliTriple C) : free S ⊣ forget S :=
  UniversalArrow.adjunction (freeUniversalArrow S)

/-- Definitional unfolding of `PaperLib.CategoryTheory.KleisliTriple.adjunction`. -/
lemma adjunction_def (S : KleisliTriple C) :
    adjunction S = UniversalArrow.adjunction (freeUniversalArrow S) := rfl

/-- Unit component of `adjunction S` at `X : C`. -/
@[simp, grind =]
lemma adjunction_unit_app (S : KleisliTriple C) (X : C) :
    (adjunction S).unit.app X = S.η X :=
  UniversalArrow.adjunction_unit_app (freeUniversalArrow S) X

/-- Counit component of `adjunction S` at `N : Algebra S`. -/
@[simp, grind =]
lemma adjunction_counit_app (S : KleisliTriple C) (N : Algebra S) :
    (adjunction S).counit.app N = freeExtendHom S N (𝟙 N.A) :=
  UniversalArrow.adjunction_counit_app (freeUniversalArrow S) N

private lemma natTrans_heq {F₁ F₂ G₁ G₂ : C ⥤ C} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {α : F₁ ⟶ G₁} {β : F₂ ⟶ G₂} (h : ∀ X : C, HEq (α.app X) (β.app X)) :
    HEq α β := by
  subst hF hG
  exact heq_of_eq (NatTrans.ext (funext fun X ↦ eq_of_heq (h X)))

private lemma monad_eq_of_heq {T₁ T₂ : Monad C} (hF : (T₁ : C ⥤ C) = (T₂ : C ⥤ C))
    (hη : HEq T₁.η T₂.η) (hμ : HEq T₁.μ T₂.μ) : T₁ = T₂ := by
  cases T₁; cases T₂; dsimp at hF; subst hF; cases eq_of_heq hη; cases eq_of_heq hμ; rfl

/-- The monad on `C` induced by `adjunction S` is strictly equal to `S.toMonad`. -/
theorem adjunction_toMonad (S : KleisliTriple C) : (adjunction S).toMonad = S.toMonad := by
  have hF : (adjunction S).toMonad.toFunctor = S.toMonad.toFunctor := by
    rw [adjunction_def, Adjunction.toMonad_coe]
    refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
    have hL : (free S ⋙ forget S).map f = S.map f := by
      dsimp [Functor.comp_map]
      rw [free_map]
      simp [map_def]
    have hR : eqToHom (rfl : S.obj X = S.obj X) ≫ S.map f ≫
        eqToHom (rfl : S.obj Y = S.obj Y) = S.map f := by
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hL.trans hR.symm
  refine monad_eq_of_heq hF ?_ ?_
  · refine natTrans_heq rfl hF fun X ↦ heq_of_eq ?_
    rw [Adjunction.toMonad_η, adjunction_unit_app]
    rfl
  · refine natTrans_heq (by rw [hF]) hF fun X ↦ heq_of_eq ?_
    rw [Adjunction.toMonad_μ]
    dsimp [Functor.whiskerRight, Functor.whiskerLeft]
    rw [adjunction_counit_app]
    have hL : (forget S).map (freeExtendHom S (freeObj S X) (𝟙 (freeObj S X).A)) = S.μ X := by
      simp [μ_def]
    exact hL

/-- Comparison functor `Algebra S ⥤ S.toMonad.Algebra` sending `(N, extend)` to
`(N.A, N.extend (𝟙 N.A))`. -/
@[expose, implicit_reducible, simps! obj_A obj_a map_f]
def algebraToMonadAlgebra (S : KleisliTriple C) : Algebra S ⥤ S.toMonad.Algebra where
  obj N :=
    { A := N.A
      a := N.extend (𝟙 N.A)
      unit := by
        have hu : S.η N.A ≫ N.extend (𝟙 N.A) = 𝟙 N.A := N.η_comp_extend (𝟙 N.A)
        exact hu
      assoc := by
        have ha : S.μ N.A ≫ N.extend (𝟙 N.A) =
            S.map (N.extend (𝟙 N.A)) ≫ N.extend (𝟙 N.A) := by
          rw [μ_def, map_def]
          simp
        exact ha }
  map {N₁ N₂} q :=
    { f := q.f
      h := by
        have hm : S.map q.f ≫ N₂.extend (𝟙 N₂.A) = N₁.extend (𝟙 N₁.A) ≫ q.f := by
          rw [map_def]
          simp
        exact hm }

attribute [grind =] algebraToMonadAlgebra_obj_A algebraToMonadAlgebra_obj_a
  algebraToMonadAlgebra_map_f

/-- Definitional unfolding of `PaperLib.CategoryTheory.KleisliTriple.algebraToMonadAlgebra`. -/
lemma algebraToMonadAlgebra_def (S : KleisliTriple C) :
    algebraToMonadAlgebra S =
      { obj := fun N ↦
          { A := N.A
            a := N.extend (𝟙 N.A)
            unit := ((algebraToMonadAlgebra S).obj N).unit
            assoc := ((algebraToMonadAlgebra S).obj N).assoc }
        map := fun q ↦ { f := q.f, h := ((algebraToMonadAlgebra S).map q).h } } :=
  rfl

/-- Inverse comparison functor `S.toMonad.Algebra ⥤ Algebra S` sending `(A, a)` to
`(A, fun h ↦ S.map h ≫ a)`. -/
@[expose, implicit_reducible]
def monadAlgebraToAlgebra (S : KleisliTriple C) : S.toMonad.Algebra ⥤ Algebra S where
  obj M :=
    { A := M.A
      extend := fun {_} h ↦ S.map h ≫ (M.a : S.obj M.A ⟶ M.A)
      η_comp_extend := fun {_} h ↦ by
        let ma : S.obj M.A ⟶ M.A := M.a
        have hunit : S.η M.A ≫ ma = 𝟙 M.A := M.unit
        change S.η _ ≫ S.map h ≫ ma = h
        rw [map_def, S.η_comp_lift_assoc, Category.assoc, hunit, Category.comp_id]
      extend_comp_extend := fun {_ _} h b ↦ by
        let ma : S.obj M.A ⟶ M.A := M.a
        have hassoc : S.map ma ≫ ma = S.μ M.A ≫ ma := M.assoc.symm
        change S.lift h ≫ S.map b ≫ ma = S.map (h ≫ S.map b ≫ ma) ≫ ma
        calc
          S.lift h ≫ S.map b ≫ ma = S.lift (h ≫ S.map b) ≫ ma := by
            rw [map_def, S.lift_comp_lift_assoc, ← map_def]
          _ = (S.map (h ≫ S.map b) ≫ S.μ M.A) ≫ ma := by
            rw [S.map_comp_μ]
          _ = S.map (h ≫ S.map b) ≫ S.map ma ≫ ma := by
            rw [Category.assoc, hassoc]
          _ = S.map (h ≫ S.map b ≫ ma) ≫ ma := by
            rw [← Category.assoc, ← S.map_comp, Category.assoc] }
  map {M N} q :=
    { f := q.f
      extend_comp := fun {_} a ↦ by
        let ma₁ : S.obj M.A ⟶ M.A := M.a
        let ma₂ : S.obj N.A ⟶ N.A := N.a
        have hq : S.map q.f ≫ ma₂ = ma₁ ≫ q.f := q.h
        change (S.map a ≫ ma₁) ≫ q.f = S.map (a ≫ q.f) ≫ ma₂
        rw [Category.assoc, ← hq, ← Category.assoc, ← S.map_comp] }

/-- Definitional unfolding of `PaperLib.CategoryTheory.KleisliTriple.monadAlgebraToAlgebra`. -/
lemma monadAlgebraToAlgebra_def (S : KleisliTriple C) :
    monadAlgebraToAlgebra S =
      { obj := fun M ↦
          { A := M.A
            extend := fun {_} h ↦ S.map h ≫ M.a
            η_comp_extend := ((monadAlgebraToAlgebra S).obj M).η_comp_extend
            extend_comp_extend := ((monadAlgebraToAlgebra S).obj M).extend_comp_extend }
        map := fun q ↦
          { f := q.f, extend_comp := ((monadAlgebraToAlgebra S).map q).extend_comp } } :=
  rfl

/-- Carrier object of `(monadAlgebraToAlgebra S).obj M`. -/
@[simp, grind =]
lemma monadAlgebraToAlgebra_obj_A (S : KleisliTriple C) (M : S.toMonad.Algebra) :
    ((monadAlgebraToAlgebra S).obj M).A = M.A := rfl

/-- Extension operation of `(monadAlgebraToAlgebra S).obj M`. -/
@[simp, grind =]
lemma monadAlgebraToAlgebra_obj_extend (S : KleisliTriple C) (M : S.toMonad.Algebra)
    {X : C} (h : X ⟶ M.A) :
    ((monadAlgebraToAlgebra S).obj M).extend h = S.map h ≫ M.a := rfl

/-- Underlying morphism of `(monadAlgebraToAlgebra S).map q`. -/
@[simp, grind =]
lemma monadAlgebraToAlgebra_map_f (S : KleisliTriple C) {M N : S.toMonad.Algebra} (q : M ⟶ N) :
    ((monadAlgebraToAlgebra S).map q).f = q.f := rfl

/-- `algebraToMonadAlgebra S` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem algebraToMonadAlgebra_comp_forget (S : KleisliTriple C) :
    algebraToMonadAlgebra S ⋙ S.toMonad.forget = forget S := rfl

/-- `monadAlgebraToAlgebra S` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem monadAlgebraToAlgebra_comp_forget (S : KleisliTriple C) :
    monadAlgebraToAlgebra S ⋙ forget S = S.toMonad.forget := rfl

/-- Strict left inverse:
`algebraToMonadAlgebra S ⋙ monadAlgebraToAlgebra S = 𝟭 (Algebra S)`. -/
theorem algebraToMonadAlgebra_comp_inv (S : KleisliTriple C) :
    algebraToMonadAlgebra S ⋙ monadAlgebraToAlgebra S = 𝟭 (Algebra S) := by
  refine Functor.ext (fun N ↦ ?_) (fun M N q ↦ ?_)
  · refine Algebra.ext rfl fun {X} a ↦ ?_
    simp [map_def]
  · ext
    simp

private lemma monadAlgebra_eq {T : Monad C} {M N : T.Algebra} (hA : M.A = N.A)
    (ha : M.a ≫ eqToHom hA = eqToHom (congrArg (T : C ⥤ C).obj hA) ≫ N.a) : M = N := by
  cases M with | mk MA Ma _ _ =>
  cases N with | mk NA Na _ _ =>
  dsimp at hA
  subst hA
  have ha' : Ma = Na := by simpa using ha
  subst ha'
  rfl

/-- Strict right inverse:
`monadAlgebraToAlgebra S ⋙ algebraToMonadAlgebra S = 𝟭 S.toMonad.Algebra`. -/
theorem monadAlgebraToAlgebra_comp_hom (S : KleisliTriple C) :
    monadAlgebraToAlgebra S ⋙ algebraToMonadAlgebra S = 𝟭 S.toMonad.Algebra := by
  refine Functor.ext (fun M ↦ ?_) (fun M N q ↦ ?_)
  · refine monadAlgebra_eq rfl ?_
    let ma : S.obj M.A ⟶ M.A := M.a
    have h1 : (S.map (𝟙 M.A) ≫ ma) ≫ 𝟙 M.A = ma := by
      rw [map_id, Category.id_comp, Category.comp_id]
    have h2 : eqToHom (congrArg (S.toMonad : C ⥤ C).obj rfl) ≫ M.a = M.a := by
      rw [eqToHom_refl, Category.id_comp]
    exact h1.trans h2.symm
  · refine Monad.Algebra.Hom.ext ?_
    have hmap : ∀ {X Y : S.toMonad.Algebra} (e : X = Y),
        (eqToHom e).f = eqToHom (congrArg Monad.Algebra.A e) := fun e ↦ by subst e; rfl
    simp [hmap]

/-- Equivalence of categories `Algebra S ≌ S.toMonad.Algebra` built from the strict inverse
comparison functors. -/
@[expose, simps! functor inverse]
def algebraEquivMonadAlgebra (S : KleisliTriple C) : Algebra S ≌ S.toMonad.Algebra where
  functor := algebraToMonadAlgebra S
  inverse := monadAlgebraToAlgebra S
  unitIso := NatIso.ofComponents
    (fun N ↦ Algebra.isoMk (Iso.refl N.A) (fun {X} a ↦ by simp [map_def]))
    (fun q ↦ by ext; simp)
  counitIso := NatIso.ofComponents
    (fun M ↦ Monad.Algebra.isoMk (Iso.refl M.A) (by
      let ma : S.obj M.A ⟶ M.A := M.a
      have h1 : S.toMonad.map (Iso.refl M.A).hom ≫ M.a = M.a := by
        dsimp; rw [Functor.map_id, Category.id_comp]
      have h2 : (S.map (𝟙 M.A) ≫ ma) ≫ (Iso.refl M.A).hom = ma := by
        dsimp; rw [map_id, Category.id_comp, Category.comp_id]
      exact h1.trans h2.symm))
    (fun q ↦ by ext; simp)
  functor_unitIso_comp N := by ext; dsimp; simp

attribute [grind =] algebraEquivMonadAlgebra_functor algebraEquivMonadAlgebra_inverse

/-- Strict isomorphism in `Cat` between `Cat.of (Algebra S)` and `Cat.of S.toMonad.Algebra`. -/
@[expose, simps]
def algebraCatIsoMonadAlgebra (S : KleisliTriple C) :
    Cat.of (Algebra S) ≅ Cat.of S.toMonad.Algebra where
  hom := (algebraToMonadAlgebra S).toCatHom
  inv := (monadAlgebraToAlgebra S).toCatHom
  hom_inv_id := by ext; exact algebraToMonadAlgebra_comp_inv S
  inv_hom_id := by ext; exact monadAlgebraToAlgebra_comp_hom S

attribute [grind =] algebraCatIsoMonadAlgebra_hom algebraCatIsoMonadAlgebra_inv

end Algebras

section OptionWitness

universe w

/-- Every pointed type `(A, a₀)` carries an Eilenberg–Moore algebra for `ofTypeMonad Option`,
interpreting `none` as `a₀` and `some x` via the supplied map `a : X ⟶ A`. -/
@[expose, implicit_reducible]
def optionPointedAlgebra {A : Type w} (a₀ : A) : Algebra (ofTypeMonad Option.{w}) where
  A := A
  extend {_} a := ↾fun o ↦ o.elim a₀ (a ·)
  η_comp_extend {_} _ := by ext _; rfl
  extend_comp_extend {_ _} _ _ := by ext o; cases o <;> rfl

/-- Carrier of `PaperLib.CategoryTheory.KleisliTriple.optionPointedAlgebra a₀`. -/
@[simp, grind =]
lemma optionPointedAlgebra_A {A : Type w} (a₀ : A) :
    (optionPointedAlgebra a₀).A = A := rfl

/-- Extension morphism of `PaperLib.CategoryTheory.KleisliTriple.optionPointedAlgebra a₀`. -/
@[simp, grind =]
lemma optionPointedAlgebra_extend {A X : Type w} (a₀ : A) (a : X ⟶ A) :
    (optionPointedAlgebra a₀).extend a = ↾fun o ↦ o.elim a₀ (a ·) := rfl

/-- Extension evaluation of `PaperLib.CategoryTheory.KleisliTriple.optionPointedAlgebra a₀`. -/
lemma optionPointedAlgebra_extend_apply {A X : Type w} (a₀ : A) (a : X ⟶ A) (o : Option X) :
    ((optionPointedAlgebra a₀).extend a) o = o.elim a₀ (a ·) := rfl

/-- Distinct basepoints on `A` yield distinct `ofTypeMonad Option`-algebra structures. -/
theorem optionPointedAlgebra_injective {A : Type w} :
    Function.Injective (optionPointedAlgebra (A := A)) := by
  intro a₀ a₁ h
  have h_heq : HEq ((optionPointedAlgebra a₀).extend (𝟙 (optionPointedAlgebra a₀).A))
      ((optionPointedAlgebra a₁).extend (𝟙 (optionPointedAlgebra a₁).A)) := by
    rw [h]
  have h_eq : ((optionPointedAlgebra a₀).extend (𝟙 A) : Option A ⟶ A) =
      (optionPointedAlgebra a₁).extend (𝟙 A) :=
    eq_of_heq h_heq
  have h_none := congrArg (fun q : Option A ⟶ A ↦ q none) h_eq
  change a₀ = a₁ at h_none
  exact h_none

/-- Concrete `ofTypeMonad Option`-algebra on `ℕ` with basepoint `0`. -/
@[expose, implicit_reducible]
def natZeroOptionAlgebra : Algebra (ofTypeMonad Option.{0}) := optionPointedAlgebra (0 : ℕ)

/-- Concrete `ofTypeMonad Option`-algebra on `ℕ` with basepoint `1`. -/
@[expose, implicit_reducible]
def natOneOptionAlgebra : Algebra (ofTypeMonad Option.{0}) := optionPointedAlgebra (1 : ℕ)

/-- The two concrete `ofTypeMonad Option`-algebra structures on `ℕ` (sending `none` to `0`
versus `1`) are distinct. -/
theorem natZeroOptionAlgebra_ne_natOneOptionAlgebra :
    natZeroOptionAlgebra ≠ natOneOptionAlgebra := by
  intro h
  have h01 : (0 : ℕ) = 1 := optionPointedAlgebra_injective h
  cases h01

/-- Positive non-degeneracy witness on `Bool`: mediating `b ↦ some (!b)` through
`freeUniversalArrow (ofTypeMonad Option) Bool` gives an endomorphism of
`freeObj (ofTypeMonad Option) Bool` distinct from `𝟙 (freeObj (ofTypeMonad Option) Bool)`. -/
theorem freeUniversalArrow_option_bool_ne_id :
    (freeUniversalArrow (ofTypeMonad Option.{0}) Bool).desc
      (Z := freeObj (ofTypeMonad Option.{0}) Bool)
      (↾fun b : Bool ↦ some (!b)) ≠ 𝟙 (freeObj (ofTypeMonad Option.{0}) Bool) := by
  intro h
  have htrue := congrArg (fun q : freeObj (ofTypeMonad Option.{0}) Bool ⟶
    freeObj (ofTypeMonad Option.{0}) Bool ↦ q.f (some true)) h
  change some false = some true at htrue
  cases htrue

/-- Concrete universal-arrow factorization witness on `Bool` into `natOneOptionAlgebra`:
mediating `b ↦ if b then 2 else 3` satisfies the universal factorization identity and maps `none`,
`some true`, and `some false` to `1`, `2`, and `3`. -/
theorem freeUniversalArrow_option_bool_natOne_fac :
    let u := freeUniversalArrow (ofTypeMonad Option.{0}) Bool
    let v : Bool ⟶ (forget (ofTypeMonad Option.{0})).obj natOneOptionAlgebra :=
      ↾fun b : Bool ↦ if b then (2 : ℕ) else (3 : ℕ)
    let q := u.desc v
    u.hom ≫ (forget (ofTypeMonad Option.{0})).map q = v ∧
      q.f none = (1 : ℕ) ∧ q.f (some true) = (2 : ℕ) ∧ q.f (some false) = (3 : ℕ) := by
  refine ⟨(freeUniversalArrow (ofTypeMonad Option.{0}) Bool).fac _, rfl, rfl, rfl⟩

end OptionWitness

end CategoryTheory.KleisliTriple

end PaperLib
