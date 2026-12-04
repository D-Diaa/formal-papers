/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.MorphismProperty.UniqueLifting
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Categorical Structure of `FiniteGrp`: Zero Objects, Epi/Mono, Isomorphisms, and Lifting

This module develops the intrinsic categorical API for `FiniteGrp.{u}` and its canonical
forgetful functor `FiniteGrp.toGrpFunctor : FiniteGrp.{u} ⥤ GrpCat.{u}`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Morphism API and isomorphisms**: pointwise morphism extensionality and evaluation,
   `FiniteGrp.homEquiv : (A ⟶ B) ≃ (A →* B)`, trivial homomorphisms `1 : A ⟶ B`, and mutual
   inverses `FiniteGrp.isoMk` / `FiniteGrp.mulEquivOfIso`, characterizing categorical isomorphisms
   via bijectivity.
2. **Zero objects, monomorphisms, and epimorphisms**: characterization of zero objects via
   subsingleton carriers, monomorphisms via trivial kernels and injectivity, and epimorphisms via
   surjectivity (reusing the coset-plus-infinity permutation construction in
   `GrpCat.SurjectiveOfEpiAuxs` with finiteness of the coset space).
3. **Forgetful functor and diagonal lifting**: fullness, faithfulness, and preservation/reflection
   of `Limits.IsZero`, `Mono`, `Epi`, `IsIso`, `HasLiftingProperty`, and
   `HasUniqueLiftingProperty` along `FiniteGrp.toGrpFunctor`.
4. **Nontrivial separation witnesses**: explicit universe-polymorphic `[Nontrivial]` finite groups
   witnessing monomorphisms that are not epimorphisms and epimorphisms that are not monomorphisms.

## Main definitions

* `FiniteGrp.homEquiv`: equivalence `(A ⟶ B) ≃ (A →* B)` in `FiniteGrp.{u}`.
* `FiniteGrp.instOneHom`: trivial homomorphism `1 : A ⟶ B` in `FiniteGrp.{u}`.
* `FiniteGrp.isoMk`, `FiniteGrp.mulEquivOfIso`: mutually inverse conversions between
  `A ≃* B` and categorical isomorphisms `A ≅ B` in `FiniteGrp.{u}`.
* `FiniteGrp.toGrpFunctor`, `FiniteGrp.instHasForgetToGrp`,
  `FiniteGrp.fullyFaithfulToGrpFunctor`: forgetful functor `FiniteGrp.{u} ⥤ GrpCat.{u}`,
  `HasForget₂` instance, and full-faithfulness witness.
* `FiniteGrp.zmodTwoToPermFinThreeHom`, `FiniteGrp.permFinThreeSignHom`,
  `FiniteGrp.zmodTwoToPermFinThree`, `FiniteGrp.permFinThreeSign`: split monomorphism
  `C₂ ⟶ S₃` and retraction `S₃ ⟶ C₂` in `FiniteGrp.{0}`.

## Main results

* `FiniteGrp.isZero_iff_subsingleton`, `FiniteGrp.instHasZeroObject`: characterization of zero
  objects in `FiniteGrp.{u}` as subsingleton groups.
* `FiniteGrp.mono_iff_ker_eq_bot`, `FiniteGrp.mono_iff_injective`: characterizations of
  monomorphisms in `FiniteGrp.{u}`.
* `FiniteGrp.surjective_of_epi`, `FiniteGrp.epi_iff_surjective`,
  `FiniteGrp.epi_iff_range_eq_top`: surjectivity and range characterizations of epimorphisms in
  `FiniteGrp.{u}`.
* `FiniteGrp.isIso_iff_bijective`, `FiniteGrp.isZero_toGrp_iff`, `FiniteGrp.mono_toGrp_iff`,
  `FiniteGrp.epi_toGrp_iff`, `FiniteGrp.isIso_toGrp_iff`,
  `FiniteGrp.hasLiftingProperty_toGrp_iff`, `FiniteGrp.hasUniqueLiftingProperty_toGrp_iff`:
  isomorphism criterion and preservation/reflection along `FiniteGrp.toGrpFunctor`.
* `FiniteGrp.exists_nontrivial_mono_not_epi`, `FiniteGrp.exists_nontrivial_epi_not_mono`:
  universe-polymorphic `[Nontrivial]` separation witnesses for monomorphisms and epimorphisms.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics
  5, Springer-Verlag, New York, 1998, Ch. I, §§4–5, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics 50, Cambridge University Press, 1994, Ch. 1, §§1.5, 1.8, 1.9, 1.12,
  ISBN 0-521-44178-1.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, Ch. 1, §§1.5–1.6 and Ch. 3,
  ISBN 0-486-80903-X.
* S. Lang, *Algebra*, 3rd ed., Springer, New York, 2002, Ch. I, §§2–5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

finite groups, category theory, zero object, monomorphism, epimorphism, lifting property
-/

public section

open CategoryTheory Limits

universe u

namespace FiniteGrp

section BasicAPI

/-- Morphisms in `FiniteGrp.{u}` are equal if they agree on every element. -/
@[scoped ext] theorem hom_ext {A B : FiniteGrp.{u}} {f g : A ⟶ B} (h : ∀ x : A, f x = g x) :
    f = g :=
  ConcreteCategory.hom_ext f g h

/-- Pointwise evaluation of the identity morphism in `FiniteGrp.{u}`. -/
@[scoped simp] theorem id_apply (A : FiniteGrp.{u}) (x : A) : (𝟙 A : A ⟶ A) x = x := rfl

/-- Pointwise evaluation of morphism composition in `FiniteGrp.{u}`. -/
@[scoped simp] theorem comp_apply {A B C : FiniteGrp.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g) x = g (f x) := rfl

/-- Equivalence between morphisms `A ⟶ B` in `FiniteGrp.{u}` and group homomorphisms `A →* B`. -/
@[expose] def homEquiv {A B : FiniteGrp.{u}} : (A ⟶ B) ≃ (A →* B) :=
  ⟨fun f ↦ f.hom.hom, fun φ ↦ InducedCategory.homMk (GrpCat.ofHom φ), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `FiniteGrp.homEquiv`. -/
theorem homEquiv_def {A B : FiniteGrp.{u}} : (homEquiv : (A ⟶ B) ≃ (A →* B)) =
    ⟨fun f ↦ f.hom.hom, fun φ ↦ InducedCategory.homMk (GrpCat.ofHom φ),
      fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Pointwise evaluation of `FiniteGrp.homEquiv f`. -/
@[simp] theorem homEquiv_apply {A B : FiniteGrp.{u}} (f : A ⟶ B) (x : A) : homEquiv f x = f x := rfl

/-- Pointwise evaluation of `FiniteGrp.homEquiv.symm φ`. -/
@[simp] theorem homEquiv_symm_apply {A B : FiniteGrp.{u}} (φ : A →* B) (x : A) :
    homEquiv.symm φ x = φ x := rfl

/-- `FiniteGrp.homEquiv` sends the identity morphism to `MonoidHom.id`. -/
@[simp] theorem homEquiv_id (A : FiniteGrp.{u}) : homEquiv (𝟙 A) = MonoidHom.id A := rfl

/-- `FiniteGrp.homEquiv` sends categorical composition to `MonoidHom.comp`. -/
@[simp] theorem homEquiv_comp {A B C : FiniteGrp.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    homEquiv (f ≫ g) = (homEquiv g).comp (homEquiv f) := rfl

/-- `FiniteGrp.homEquiv` is left inverse to `FiniteGrp.ofHom`. -/
@[simp] theorem homEquiv_ofHom {X Y : Type u} [Group X] [Finite X] [Group Y] [Finite Y]
    (φ : X →* Y) : homEquiv (ofHom φ) = φ := rfl

/-- `FiniteGrp.homEquiv.symm` sends `MonoidHom.id` to the identity morphism. -/
@[simp] theorem homEquiv_symm_id (A : FiniteGrp.{u}) : homEquiv.symm (MonoidHom.id A) = 𝟙 A := rfl

/-- `FiniteGrp.homEquiv.symm` sends `MonoidHom.comp` to categorical composition. -/
@[simp] theorem homEquiv_symm_comp {A B C : FiniteGrp.{u}} (φ : A →* B) (ψ : B →* C) :
    homEquiv.symm (ψ.comp φ) = homEquiv.symm φ ≫ homEquiv.symm ψ := rfl

/-- The underlying `MonoidHom` of `f.hom` agrees with `FiniteGrp.homEquiv f`. -/
theorem hom_hom_eq_homEquiv {A B : FiniteGrp.{u}} (f : A ⟶ B) : f.hom.hom = homEquiv f := rfl

/-- Pointwise evaluation of `f.hom` agrees with `f`. -/
@[scoped simp] theorem hom_apply {A B : FiniteGrp.{u}} (f : A ⟶ B) (x : A) : f.hom x = f x := rfl

/-- `FiniteGrp.ofHom` preserves identity homomorphisms. -/
@[scoped simp] theorem ofHom_id (X : Type u) [Group X] [Finite X] :
    ofHom (MonoidHom.id X) = 𝟙 (of X) :=
  rfl

/-- `FiniteGrp.ofHom` preserves composition of group homomorphisms. -/
@[scoped simp] theorem ofHom_comp {X Y Z : Type u} [Group X] [Finite X] [Group Y] [Finite Y]
    [Group Z] [Finite Z] (f : X →* Y) (g : Y →* Z) : ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- The trivial homomorphism `1 : A ⟶ B` between objects of `FiniteGrp.{u}`. -/
scoped instance instOneHom (A B : FiniteGrp.{u}) : One (A ⟶ B) := ⟨homEquiv.symm 1⟩

/-- The trivial morphism `1 : A ⟶ B` evaluates to `1` at every element. -/
@[scoped simp] theorem one_apply (A B : FiniteGrp.{u}) (x : A) : (1 : A ⟶ B) x = 1 := rfl

/-- `FiniteGrp.homEquiv` sends `1 : A ⟶ B` to the trivial group homomorphism. -/
@[scoped simp] theorem homEquiv_one (A B : FiniteGrp.{u}) : homEquiv (1 : A ⟶ B) = 1 := rfl

/-- Construct an isomorphism `A ≅ B` in `FiniteGrp.{u}` from `e : A ≃* B`. -/
@[expose] def isoMk {A B : FiniteGrp.{u}} (e : A ≃* B) : A ≅ B :=
  { hom := homEquiv.symm e.toMonoidHom, inv := homEquiv.symm e.symm.toMonoidHom }

/-- Definitional formula for `FiniteGrp.isoMk`. -/
theorem isoMk_def {A B : FiniteGrp.{u}} (e : A ≃* B) :
    isoMk e = { hom := homEquiv.symm e.toMonoidHom, inv := homEquiv.symm e.symm.toMonoidHom } := rfl

/-- The forward morphism of `FiniteGrp.isoMk e`. -/
@[simp] theorem isoMk_hom {A B : FiniteGrp.{u}} (e : A ≃* B) :
    (isoMk e).hom = homEquiv.symm e.toMonoidHom := rfl

/-- The inverse morphism of `FiniteGrp.isoMk e`. -/
@[simp] theorem isoMk_inv {A B : FiniteGrp.{u}} (e : A ≃* B) :
    (isoMk e).inv = homEquiv.symm e.symm.toMonoidHom := rfl

/-- Pointwise evaluation of `(FiniteGrp.isoMk e).hom`. -/
theorem isoMk_hom_apply {A B : FiniteGrp.{u}} (e : A ≃* B) (x : A) : (isoMk e).hom x = e x := rfl

/-- Pointwise evaluation of `(FiniteGrp.isoMk e).inv`. -/
theorem isoMk_inv_apply {A B : FiniteGrp.{u}} (e : A ≃* B) (y : B) :
    (isoMk e).inv y = e.symm y := rfl

/-- Extract the underlying multiplicative equivalence `A ≃* B` from `e : A ≅ B` in `FiniteGrp`. -/
@[expose] def mulEquivOfIso {A B : FiniteGrp.{u}} (e : A ≅ B) : A ≃* B :=
  MonoidHom.toMulEquiv (homEquiv e.hom) (homEquiv e.inv)
    (by ext x; exact ConcreteCategory.congr_hom e.hom_inv_id x)
    (by ext y; exact ConcreteCategory.congr_hom e.inv_hom_id y)

/-- Definitional formula for `FiniteGrp.mulEquivOfIso`. -/
theorem mulEquivOfIso_def {A B : FiniteGrp.{u}} (e : A ≅ B) :
    mulEquivOfIso e = MonoidHom.toMulEquiv (homEquiv e.hom) (homEquiv e.inv)
      (by ext x; exact ConcreteCategory.congr_hom e.hom_inv_id x)
      (by ext y; exact ConcreteCategory.congr_hom e.inv_hom_id y) := rfl

/-- Pointwise evaluation of `FiniteGrp.mulEquivOfIso e`. -/
@[simp] theorem mulEquivOfIso_apply {A B : FiniteGrp.{u}} (e : A ≅ B) (x : A) :
    mulEquivOfIso e x = e.hom x := rfl

/-- Pointwise evaluation of `(FiniteGrp.mulEquivOfIso e).symm`. -/
@[simp] theorem mulEquivOfIso_symm_apply {A B : FiniteGrp.{u}} (e : A ≅ B) (y : B) :
    (mulEquivOfIso e).symm y = e.inv y := rfl

/-- `FiniteGrp.mulEquivOfIso` is left inverse to `FiniteGrp.isoMk`. -/
@[simp] theorem mulEquivOfIso_isoMk {A B : FiniteGrp.{u}} (e : A ≃* B) :
    mulEquivOfIso (isoMk e) = e := by ext; rfl

/-- `FiniteGrp.isoMk` is left inverse to `FiniteGrp.mulEquivOfIso`. -/
@[simp] theorem isoMk_mulEquivOfIso {A B : FiniteGrp.{u}} (e : A ≅ B) :
    isoMk (mulEquivOfIso e) = e := by ext; rfl

/-- A morphism in `FiniteGrp.{u}` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {A B : FiniteGrp.{u}} (f : A ⟶ B) : IsIso f ↔ Function.Bijective f :=
  ⟨fun _ ↦ (mulEquivOfIso (asIso f)).bijective,
    fun hf ↦ (isoMk (MulEquiv.ofBijective (homEquiv f) hf)).isIso_hom⟩

end BasicAPI

section ZeroAndEpiMono

/-- Any subsingleton finite group is a zero object in `FiniteGrp.{u}`. -/
theorem isZero_of_subsingleton (G : FiniteGrp.{u}) [Subsingleton G] : Limits.IsZero G := by
  refine ⟨fun X ↦ ⟨⟨⟨1⟩, fun f ↦ ?_⟩⟩, fun X ↦ ⟨⟨⟨1⟩, fun f ↦ ?_⟩⟩⟩
  · ext x; change f x = 1; rw [Subsingleton.elim x 1, ← homEquiv_apply, map_one]
  · ext x; exact Subsingleton.elim _ _

/-- The category `FiniteGrp.{u}` has a zero object, witnessed by `FiniteGrp.of PUnit.{u + 1}`. -/
scoped instance instHasZeroObject : Limits.HasZeroObject FiniteGrp.{u} :=
  have : Subsingleton (FiniteGrp.of PUnit.{u + 1}) := inferInstanceAs (Subsingleton PUnit.{u + 1})
  ⟨⟨FiniteGrp.of PUnit.{u + 1}, isZero_of_subsingleton _⟩⟩

/-- Every zero object in `FiniteGrp.{u}` has a subsingleton underlying carrier. -/
theorem subsingleton_of_isZero {G : FiniteGrp.{u}} (h : Limits.IsZero G) : Subsingleton G :=
  have : Subsingleton (FiniteGrp.of PUnit.{u + 1}) := inferInstanceAs (Subsingleton PUnit.{u + 1})
  (mulEquivOfIso (h.iso (isZero_of_subsingleton (FiniteGrp.of PUnit.{u + 1})))).subsingleton

/-- An object of `FiniteGrp.{u}` is a zero object iff its carrier is a subsingleton. -/
@[scoped simp, scoped grind =] theorem isZero_iff_subsingleton {G : FiniteGrp.{u}} :
    Limits.IsZero G ↔ Subsingleton G := ⟨subsingleton_of_isZero, fun _ ↦ isZero_of_subsingleton G⟩

/-- `FiniteGrp.of G` is a zero object iff `G` is a subsingleton. -/
theorem isZero_of_iff_subsingleton {G : Type u} [Group G] [Finite G] :
    Limits.IsZero (FiniteGrp.of G) ↔ Subsingleton G := isZero_iff_subsingleton

/-- A morphism in `FiniteGrp.{u}` is a monomorphism iff its kernel is trivial. -/
theorem mono_iff_ker_eq_bot {A B : FiniteGrp.{u}} (f : A ⟶ B) : Mono f ↔ (homEquiv f).ker = ⊥ := by
  refine ⟨fun _ ↦ MonoidHom.ker_eq_bot_of_cancel fun u v huv ↦ ?_, fun h ↦
    ConcreteCategory.mono_of_injective f ((MonoidHom.ker_eq_bot_iff (homEquiv f)).mp h)⟩
  let K : FiniteGrp.{u} := FiniteGrp.of (homEquiv f).ker
  have hcancel : (homEquiv.symm u : K ⟶ A) ≫ f = (homEquiv.symm v : K ⟶ A) ≫ f := by
    ext x; exact DFunLike.congr_fun huv x
  exact homEquiv.symm.injective ((cancel_mono f).mp hcancel)

/-- A morphism in `FiniteGrp.{u}` is a monomorphism iff its underlying map is injective. -/
theorem mono_iff_injective {A B : FiniteGrp.{u}} (f : A ⟶ B) : Mono f ↔ Function.Injective f :=
  (mono_iff_ker_eq_bot f).trans (MonoidHom.ker_eq_bot_iff (homEquiv f))

/-- Every epimorphism in `FiniteGrp.{u}` is surjective, proved by transferring the coset-plus-
infinity permutation action from `GrpCat.SurjectiveOfEpiAuxs` into `FiniteGrp.{u}`. -/
theorem surjective_of_epi {A B : FiniteGrp.{u}} (f : A ⟶ B) [Epi f] : Function.Surjective f := by
  let X' := GrpCat.SurjectiveOfEpiAuxs.XWithInfinity f.hom
  let toOpt : X' → Option (Set B)
    | .infinity => none
    | .fromCoset s => some s.1
  have hinj : Function.Injective toOpt := fun x₁ x₂ h ↦ by
    cases x₁ with
    | fromCoset s₁ =>
      cases x₂ with
      | fromCoset s₂ => exact congrArg _ (Subtype.ext (Option.some.inj h))
      | infinity => exact absurd h (Option.some_ne_none _)
    | infinity =>
      cases x₂ with
      | fromCoset s₂ => exact absurd h.symm (Option.some_ne_none _)
      | infinity => rfl
  have : Finite X' := Finite.of_injective toOpt hinj
  let P : FiniteGrp.{u} := FiniteGrp.of (Equiv.Perm X')
  have hcomp : f ≫ (homEquiv.symm (GrpCat.SurjectiveOfEpiAuxs.g f.hom) : B ⟶ P) =
      f ≫ (homEquiv.symm (GrpCat.SurjectiveOfEpiAuxs.h f.hom) : B ⟶ P) := by
    ext a
    exact ConcreteCategory.congr_hom (GrpCat.SurjectiveOfEpiAuxs.comp_eq f.hom) a
  intro b
  by_contra hb
  exact GrpCat.SurjectiveOfEpiAuxs.g_ne_h f.hom b (fun ⟨a, ha⟩ ↦ hb ⟨a, ha⟩)
    (homEquiv.symm.injective ((cancel_epi f).mp hcomp))

/-- A morphism in `FiniteGrp.{u}` is an epimorphism iff its underlying map is surjective. -/
theorem epi_iff_surjective {A B : FiniteGrp.{u}} (f : A ⟶ B) : Epi f ↔ Function.Surjective f :=
  ⟨fun _ ↦ surjective_of_epi f, ConcreteCategory.epi_of_surjective f⟩

/-- A morphism in `FiniteGrp.{u}` is an epimorphism iff its range subgroup is `⊤`. -/
theorem epi_iff_range_eq_top {A B : FiniteGrp.{u}} (f : A ⟶ B) : Epi f ↔ (homEquiv f).range = ⊤ :=
  (epi_iff_surjective f).trans (MonoidHom.range_eq_top (f := homEquiv f)).symm

end ZeroAndEpiMono

section ForgetToGrp

/-- The canonical forgetful functor `FiniteGrp.{u} ⥤ GrpCat.{u}` induced by `FiniteGrp.toGrp`. -/
@[expose] def toGrpFunctor : FiniteGrp.{u} ⥤ GrpCat.{u} := inducedFunctor FiniteGrp.toGrp

/-- Definitional formula for `FiniteGrp.toGrpFunctor`. -/
theorem toGrpFunctor_def : toGrpFunctor.{u} = inducedFunctor FiniteGrp.toGrp := rfl

/-- Object action of `FiniteGrp.toGrpFunctor`. -/
theorem toGrpFunctor_obj (G : FiniteGrp.{u}) : toGrpFunctor.obj G = G.toGrp := rfl

/-- Morphism action of `FiniteGrp.toGrpFunctor`. -/
theorem toGrpFunctor_map {A B : FiniteGrp.{u}} (f : A ⟶ B) : toGrpFunctor.map f = f.hom := rfl

/-- Pointwise evaluation of `FiniteGrp.toGrpFunctor.map f`. -/
@[simp] theorem toGrpFunctor_map_apply {A B : FiniteGrp.{u}} (f : A ⟶ B) (x : A) :
    toGrpFunctor.map f x = f x := rfl

/-- Concrete forgetful functor instance from `FiniteGrp.{u}` to `GrpCat.{u}`. -/
scoped instance instHasForgetToGrp : HasForget₂ FiniteGrp.{u} GrpCat.{u} :=
  ⟨toGrpFunctor.{u}, rfl⟩

/-- `forget₂ FiniteGrp.{u} GrpCat.{u}` coincides definitionally with `FiniteGrp.toGrpFunctor`. -/
@[scoped simp] theorem forget₂_grp_eq : forget₂ FiniteGrp.{u} GrpCat.{u} = toGrpFunctor.{u} := rfl

/-- Full and faithful witness for `FiniteGrp.toGrpFunctor`. -/
@[expose] def fullyFaithfulToGrpFunctor : toGrpFunctor.{u}.FullyFaithful :=
  fullyFaithfulInducedFunctor FiniteGrp.toGrp

/-- `FiniteGrp.toGrpFunctor` is full. -/
instance instFullToGrpFunctor : toGrpFunctor.{u}.Full := fullyFaithfulToGrpFunctor.full

/-- `FiniteGrp.toGrpFunctor` is faithful. -/
instance instFaithfulToGrpFunctor : toGrpFunctor.{u}.Faithful := fullyFaithfulToGrpFunctor.faithful

/-- `forget₂ FiniteGrp GrpCat` is full. -/
scoped instance instFullForgetToGrp : (forget₂ FiniteGrp.{u} GrpCat.{u}).Full :=
  instFullToGrpFunctor

/-- `FiniteGrp.toGrpFunctor` preserves zero objects. -/
theorem isZero_toGrp_of_isZero {G : FiniteGrp.{u}} (h : Limits.IsZero G) :
    Limits.IsZero (toGrpFunctor.obj G) :=
  have : Subsingleton G.toGrp := subsingleton_of_isZero h
  GrpCat.isZero_of_subsingleton G.toGrp

/-- `FiniteGrp.toGrpFunctor` reflects zero objects. -/
theorem isZero_of_isZero_toGrp {G : FiniteGrp.{u}} (h : Limits.IsZero (toGrpFunctor.obj G)) :
    Limits.IsZero G := Limits.IsZero.of_full_of_faithful_of_isZero toGrpFunctor G h

/-- `FiniteGrp.toGrpFunctor.obj G` is zero in `GrpCat.{u}` iff `G` is zero in `FiniteGrp.{u}`. -/
@[simp] theorem isZero_toGrp_iff (G : FiniteGrp.{u}) :
    Limits.IsZero (toGrpFunctor.obj G) ↔ Limits.IsZero G :=
  ⟨isZero_of_isZero_toGrp, isZero_toGrp_of_isZero⟩

/-- `FiniteGrp.toGrpFunctor` preserves monomorphisms. -/
instance instPreservesMonomorphismsToGrpFunctor : toGrpFunctor.{u}.PreservesMonomorphisms where
  preserves f hf := (GrpCat.mono_iff_injective (toGrpFunctor.map f)).mpr
    ((mono_iff_injective f).mp hf)

/-- `FiniteGrp.toGrpFunctor` preserves epimorphisms. -/
instance instPreservesEpimorphismsToGrpFunctor : toGrpFunctor.{u}.PreservesEpimorphisms where
  preserves f hf := (GrpCat.epi_iff_surjective (toGrpFunctor.map f)).mpr
    ((epi_iff_surjective f).mp hf)

/-- `forget FiniteGrp.{u}` preserves monomorphisms. -/
scoped instance instPreservesMonomorphismsForget : (forget FiniteGrp.{u}).PreservesMonomorphisms
    where
  preserves f hf := by rwa [mono_iff_injective, ← CategoryTheory.ofHom_mono_iff_injective] at hf

/-- `forget FiniteGrp.{u}` preserves epimorphisms. -/
scoped instance instPreservesEpimorphismsForget : (forget FiniteGrp.{u}).PreservesEpimorphisms
    where
  preserves f hf := by rwa [epi_iff_surjective, ← CategoryTheory.ofHom_epi_iff_surjective] at hf

/-- `forget FiniteGrp.{u}` reflects isomorphisms. -/
scoped instance instReflectsIsomorphismsForget : (forget FiniteGrp.{u}).ReflectsIsomorphisms
    where
  reflects f hf :=
    (isIso_iff_bijective f).mpr ((CategoryTheory.isIso_iff_bijective ((forget _).map f)).mp hf)

/-- `FiniteGrp.toGrpFunctor` preserves and reflects monomorphisms. -/
theorem mono_toGrp_iff {A B : FiniteGrp.{u}} (f : A ⟶ B) :
    Mono (toGrpFunctor.map f) ↔ Mono f := ⟨toGrpFunctor.mono_of_mono_map, fun _ ↦ inferInstance⟩

/-- `FiniteGrp.toGrpFunctor` preserves and reflects epimorphisms. -/
theorem epi_toGrp_iff {A B : FiniteGrp.{u}} (f : A ⟶ B) :
    Epi (toGrpFunctor.map f) ↔ Epi f := ⟨toGrpFunctor.epi_of_epi_map, fun _ ↦ inferInstance⟩

/-- `FiniteGrp.toGrpFunctor` preserves and reflects isomorphisms. -/
@[simp] theorem isIso_toGrp_iff {A B : FiniteGrp.{u}} (f : A ⟶ B) :
    IsIso (toGrpFunctor.map f) ↔ IsIso f := isIso_iff_of_reflects_iso f toGrpFunctor

/-- `FiniteGrp.toGrpFunctor` preserves and reflects `HasLiftingProperty`. -/
@[simp] theorem hasLiftingProperty_toGrp_iff {A B X Y : FiniteGrp.{u}} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty (toGrpFunctor.map i) (toGrpFunctor.map p) ↔ HasLiftingProperty i p := by
  let hF := fullyFaithfulToGrpFunctor.{u}
  refine ⟨fun h ↦ ⟨fun sq ↦ ?_⟩, fun h ↦ ⟨fun {f' g'} sq' ↦ ?_⟩⟩
  · have sq' := sq.map toGrpFunctor
    exact ⟨⟨{ l := hF.preimage sq'.lift
              fac_left := toGrpFunctor.map_injective (by simp [sq'.fac_left])
              fac_right := toGrpFunctor.map_injective (by simp [sq'.fac_right]) }⟩⟩
  · have sq : CommSq (hF.preimage f') i p (hF.preimage g') :=
      ⟨toGrpFunctor.map_injective (by simp [sq'.w])⟩
    exact ⟨⟨{ l := toGrpFunctor.map sq.lift
              fac_left := by rw [← toGrpFunctor.map_comp, sq.fac_left, hF.map_preimage]
              fac_right := by rw [← toGrpFunctor.map_comp, sq.fac_right, hF.map_preimage] }⟩⟩

/-- `FiniteGrp.toGrpFunctor` preserves and reflects `HasUniqueLiftingProperty`. -/
theorem hasUniqueLiftingProperty_toGrp_iff {A B X Y : FiniteGrp.{u}} (i : A ⟶ B)
    (p : X ⟶ Y) :
    HasUniqueLiftingProperty (toGrpFunctor.map i) (toGrpFunctor.map p) ↔
      HasUniqueLiftingProperty i p := by
  let hF := fullyFaithfulToGrpFunctor.{u}
  refine ⟨fun h ↦
    { toHasLiftingProperty := (hasLiftingProperty_toGrp_iff i p).mp h.toHasLiftingProperty
      subsingleton_liftStruct := fun sq ↦ ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <|
        toGrpFunctor.map_injective <| HasUniqueLiftingProperty.lift_eq_of_fac
          (sq.map toGrpFunctor) (toGrpFunctor.map l₁.l) (toGrpFunctor.map l₂.l)
          (by rw [← toGrpFunctor.map_comp, l₁.fac_left])
          (by rw [← toGrpFunctor.map_comp, l₁.fac_right])
          (by rw [← toGrpFunctor.map_comp, l₂.fac_left])
          (by rw [← toGrpFunctor.map_comp, l₂.fac_right])⟩ },
    fun h ↦
    { toHasLiftingProperty := (hasLiftingProperty_toGrp_iff i p).mpr h.toHasLiftingProperty
      subsingleton_liftStruct := fun {f' g'} sq' ↦ ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| by
        have sq : CommSq (hF.preimage f') i p (hF.preimage g') :=
          ⟨toGrpFunctor.map_injective (by simp [sq'.w])⟩
        have hl : hF.preimage l₁.l = hF.preimage l₂.l :=
          HasUniqueLiftingProperty.lift_eq_of_fac sq (hF.preimage l₁.l) (hF.preimage l₂.l)
            (toGrpFunctor.map_injective (by simp [l₁.fac_left]))
            (toGrpFunctor.map_injective (by simp [l₁.fac_right]))
            (toGrpFunctor.map_injective (by simp [l₂.fac_left]))
            (toGrpFunctor.map_injective (by simp [l₂.fac_right]))
        simpa using congrArg toGrpFunctor.map hl⟩ }⟩

end ForgetToGrp

section Witnesses

private theorem zmodTwo_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

/-- Homomorphism `Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3)` sending the generator to
`Equiv.swap 0 1`. -/
@[expose] def zmodTwoToPermFinThreeHom : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun x := if x.toAdd = 0 then 1 else Equiv.swap 0 1
  map_one' := rfl
  map_mul' x y := by
    rw [toAdd_mul]
    have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hcases x.toAdd with hx | hx <;> rcases hcases y.toAdd with hy | hy <;>
      simp [hx, hy, h11]

/-- Pointwise evaluation of `FiniteGrp.zmodTwoToPermFinThreeHom`. -/
@[simp] theorem zmodTwoToPermFinThreeHom_apply (x : Multiplicative (ZMod 2)) :
    zmodTwoToPermFinThreeHom x = if x.toAdd = 0 then 1 else Equiv.swap 0 1 := rfl

/-- Sign homomorphism `Equiv.Perm (Fin 3) →* Multiplicative (ZMod 2)`. -/
@[expose] def permFinThreeSignHom : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 2) where
  toFun σ := if Equiv.Perm.sign σ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := rfl
  map_mul' σ₁ σ₂ := by
    rw [map_mul]; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h₂ | h₂ <;>
      simp [h₁, h₂, ← ofAdd_add, h11]

/-- Pointwise evaluation of `FiniteGrp.permFinThreeSignHom`. -/
@[simp] theorem permFinThreeSignHom_apply (σ : Equiv.Perm (Fin 3)) :
    permFinThreeSignHom σ =
      if Equiv.Perm.sign σ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2) := rfl

/-- Morphism `Multiplicative (ZMod 2) ⟶ Equiv.Perm (Fin 3)` in `FiniteGrp.{0}`. -/
@[expose] def zmodTwoToPermFinThree :
    FiniteGrp.of (Multiplicative (ZMod 2)) ⟶ FiniteGrp.of (Equiv.Perm (Fin 3)) :=
  ofHom zmodTwoToPermFinThreeHom

/-- Alternating sign morphism `Equiv.Perm (Fin 3) ⟶ Multiplicative (ZMod 2)` in `FiniteGrp.{0}`. -/
@[expose] def permFinThreeSign :
    FiniteGrp.of (Equiv.Perm (Fin 3)) ⟶ FiniteGrp.of (Multiplicative (ZMod 2)) :=
  ofHom permFinThreeSignHom

/-- `zmodTwoToPermFinThree` is a section of `permFinThreeSign`. -/
@[simp] theorem zmodTwoToPermFinThree_comp_permFinThreeSign :
    zmodTwoToPermFinThree ≫ permFinThreeSign = 𝟙 (FiniteGrp.of (Multiplicative (ZMod 2))) := by
  rw [zmodTwoToPermFinThree, permFinThreeSign, ← ofHom_comp, ← ofHom_id]
  congr 1; apply MonoidHom.ext; intro x; apply Multiplicative.toAdd.injective
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  rcases zmodTwo_cases x.toAdd with hx | hx
  · simp [hx]
  · simp [hx, hs]

/-- `zmodTwoToPermFinThree` is a monomorphism in `FiniteGrp.{0}`. -/
theorem mono_zmodTwoToPermFinThree : Mono zmodTwoToPermFinThree :=
  mono_of_mono_fac zmodTwoToPermFinThree_comp_permFinThreeSign

/-- `zmodTwoToPermFinThree` is not an epimorphism in `FiniteGrp.{0}`. -/
theorem not_epi_zmodTwoToPermFinThree : ¬ Epi zmodTwoToPermFinThree := by
  rw [epi_iff_surjective]; intro (hsurj : Function.Surjective zmodTwoToPermFinThreeHom)
  obtain ⟨x, hx⟩ := hsurj (Equiv.swap (0 : Fin 3) 2)
  have hx0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hx
  rw [zmodTwoToPermFinThreeHom_apply] at hx0
  rcases zmodTwo_cases x.toAdd with h | h <;> rw [h] at hx0 <;>
    exact absurd (congrArg Fin.val hx0) (by decide)

/-- `permFinThreeSign` is an epimorphism in `FiniteGrp.{0}`. -/
theorem epi_permFinThreeSign : Epi permFinThreeSign :=
  epi_of_epi_fac zmodTwoToPermFinThree_comp_permFinThreeSign

/-- `permFinThreeSign` is not a monomorphism in `FiniteGrp.{0}`. -/
theorem not_mono_permFinThreeSign : ¬ Mono permFinThreeSign := by
  rw [mono_iff_injective]; intro hinj
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hs : Equiv.Perm.sign σ = 1 := by simp [σ]
  have hsign : permFinThreeSign σ = permFinThreeSign 1 := by
    change permFinThreeSignHom σ = permFinThreeSignHom 1; simp [hs]
  have h0 := congrArg (fun τ : Equiv.Perm (Fin 3) ↦ τ 0) (hinj hsign)
  exact absurd (congrArg Fin.val h0) (by decide)

private def uliftZModTwoToPermFinThree :
    FiniteGrp.of (ULift.{u} (Multiplicative (ZMod 2))) ⟶
      FiniteGrp.of (ULift.{u} (Equiv.Perm (Fin 3))) :=
  ofHom ((MulEquiv.ulift.symm :
      Equiv.Perm (Fin 3) ≃* ULift.{u} (Equiv.Perm (Fin 3))).toMonoidHom.comp
    (zmodTwoToPermFinThreeHom.comp
      (MulEquiv.ulift :
        ULift.{u} (Multiplicative (ZMod 2)) ≃* Multiplicative (ZMod 2)).toMonoidHom))

private def uliftPermFinThreeSign :
    FiniteGrp.of (ULift.{u} (Equiv.Perm (Fin 3))) ⟶
      FiniteGrp.of (ULift.{u} (Multiplicative (ZMod 2))) :=
  ofHom ((MulEquiv.ulift.symm :
      Multiplicative (ZMod 2) ≃* ULift.{u} (Multiplicative (ZMod 2))).toMonoidHom.comp
    (permFinThreeSignHom.comp
      (MulEquiv.ulift :
        ULift.{u} (Equiv.Perm (Fin 3)) ≃* Equiv.Perm (Fin 3)).toMonoidHom))

private theorem uliftZModTwo_comp_uliftPermFinThreeSign :
    uliftZModTwoToPermFinThree.{u} ≫ uliftPermFinThreeSign.{u} =
      𝟙 (FiniteGrp.of (ULift.{u} (Multiplicative (ZMod 2)))) := by
  ext ⟨x⟩
  change ULift.up (permFinThreeSignHom (zmodTwoToPermFinThreeHom x)) = ULift.up x
  congr 1
  exact ConcreteCategory.congr_hom zmodTwoToPermFinThree_comp_permFinThreeSign x

private theorem nontrivial_uliftZModTwo :
    Nontrivial (FiniteGrp.of (ULift.{u} (Multiplicative (ZMod 2)))) :=
  ⟨⟨Multiplicative.ofAdd (0 : ZMod 2)⟩, ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩,
    fun h ↦ absurd (congrArg (fun z ↦ z.down.toAdd) h) (by decide)⟩

private theorem nontrivial_uliftPermFinThree :
    Nontrivial (FiniteGrp.of (ULift.{u} (Equiv.Perm (Fin 3)))) :=
  Equiv.ulift.symm.injective.nontrivial

/-- Nontrivial witness of a monomorphism in `FiniteGrp.{u}` that is not an epimorphism. -/
theorem exists_nontrivial_mono_not_epi :
    ∃ (A B : FiniteGrp.{u}) (f : A ⟶ B), Nontrivial A ∧ Nontrivial B ∧ Mono f ∧ ¬ Epi f := by
  refine ⟨_, _, uliftZModTwoToPermFinThree.{u}, nontrivial_uliftZModTwo.{u},
    nontrivial_uliftPermFinThree.{u},
    mono_of_mono_fac uliftZModTwo_comp_uliftPermFinThreeSign.{u}, ?_⟩
  rw [epi_iff_surjective]
  intro hsurj
  apply not_epi_zmodTwoToPermFinThree
  rw [epi_iff_surjective]
  intro y
  obtain ⟨⟨x⟩, hx⟩ := hsurj ⟨y⟩
  exact ⟨x, congrArg ULift.down hx⟩

/-- Nontrivial witness of an epimorphism in `FiniteGrp.{u}` that is not a monomorphism. -/
theorem exists_nontrivial_epi_not_mono :
    ∃ (A B : FiniteGrp.{u}) (f : A ⟶ B), Nontrivial A ∧ Nontrivial B ∧ Epi f ∧ ¬ Mono f := by
  refine ⟨_, _, uliftPermFinThreeSign.{u}, nontrivial_uliftPermFinThree.{u},
    nontrivial_uliftZModTwo.{u},
    epi_of_epi_fac uliftZModTwo_comp_uliftPermFinThreeSign.{u}, ?_⟩
  rw [mono_iff_injective]
  intro hinj
  apply not_mono_permFinThreeSign
  rw [mono_iff_injective]
  intro a b hab
  exact congrArg ULift.down (@hinj ⟨a⟩ ⟨b⟩ (congrArg ULift.up hab))

end Witnesses

end FiniteGrp
