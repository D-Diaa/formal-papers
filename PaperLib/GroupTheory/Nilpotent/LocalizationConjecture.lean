/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import PaperLib.CategoryTheory.MorphismProperty.UniqueLifting
public import PaperLib.GroupTheory.Nilpotent.TransfiniteCentral

import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Terminal Unique Orthogonal Reflections and Farjoun's Nilpotent Group Localization Conjecture

This module develops the idempotent localization monad induced by terminal unique orthogonal
reflections in any category with a zero object, specializes to $f$-local groups in `GrpCat`, and
formulates Farjoun's Nilpotent Group Localization Conjecture, accompanied by unconditional
epimorphic localization results for nilpotent groups, a concrete counterexample showing that
epimorphic idempotent (and even terminal unique reflection) monads on `GrpCat` need not preserve
transfinite nilpotency, and the concrete abelianization reflection on the free group of rank $2$.
All theorems and instances are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.MorphismProperty.HasTerminalUniqueReflection`: existence of a
  `(W.urlp.ullp, W.urlp)`-reflection `X ⟶ LX ⟶ 0` for every object `X` in a category with a
  zero object.
* `PaperLib.CategoryTheory.MorphismProperty.terminalReflectionMonad`: the idempotent localization
  monad on `C` induced by `[W.HasTerminalUniqueReflection]`.
* `PaperLib.CategoryTheory.MorphismProperty.terminalReflectionMonadObjIso`: canonical comparison
  isomorphism `W.terminalReflectionMonad.obj X ≅ Y` for any `(W.urlp.ullp, W.urlp)`-reflection
  `X ⟶ Y`.
* `PaperLib.GrpCat.IsFLocal`: predicate expressing that a group `A : GrpCat.{u}` is `f`-local
  (its terminal map `A ⟶ 0` has the unique right lifting property against `f`).
* `PaperLib.GrpCat.freeTwoAbelianizationHom`: canonical abelianization homomorphism
  `FreeGroup (ULift.{u} (Fin 2)) ⟶ ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)`.
* `PaperLib.GrpCat.freeTwoReflectionObjIsoAbelianization`,
  `PaperLib.GrpCat.freeTwoReflectionObjFreeTwoIso`: canonical comparison isomorphisms identifying
  the `{freeTwoAbelianizationHom}`-reflection of `G` with `Abelianization G` and of `F_2` with
  `ℤ × ℤ`.
* `PaperLib.Group.FarjounNilpotentLocalizationConjecture`: canonical open-conjecture predicate
  asserting that every idempotent monad on `GrpCat.{u}` preserves nilpotent groups.

## Main results

* `PaperLib.CategoryTheory.Monad.IsIdempotent.of_epi_eta_app`: every monad whose unit components
  are epimorphisms is idempotent.
* `PaperLib.CategoryTheory.hasUniqueLiftingProperty_toZero_iff_bijective`: bijectivity criterion
  for unique diagonal lifting against `A ⟶ 0`.
* `PaperLib.CategoryTheory.MorphismProperty.mem_ullp_single_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.mem_urlp_single_iff`: singleton unique-lifting
  characterizations.
* `PaperLib.CategoryTheory.MorphismProperty.instIsIdempotentTerminalReflectionMonad`,
  `PaperLib.CategoryTheory.MorphismProperty.isLocalObj_terminalReflectionMonad_iff`:
  idempotence of `W.terminalReflectionMonad` and characterization of its local objects.
* `PaperLib.GrpCat.isFLocal_iff_bijective_precomp`,
  `PaperLib.GrpCat.isFLocal_freeTwoAbelianizationHom_iff`,
  `PaperLib.GrpCat.instHasTerminalUniqueReflectionFreeTwoAbelianizationHom`: bijectivity and
  commutativity characterizations of `f`-local groups and realization of the
  `{freeTwoAbelianizationHom}`-reflection by abelianization.
* `PaperLib.Group.isNilpotent_terminalReflectionMonad_of_conjecture`: conditional specialization of
  Farjoun's Nilpotent Group Localization Conjecture to `W.terminalReflectionMonad`.
* `PaperLib.Group.isNilpotent_monad_obj_of_epi_eta`,
  `PaperLib.Group.nilpotencyClass_monad_obj_le_of_epi_eta`,
  `PaperLib.Group.isNilpotent_monad_obj_of_forall_epi_eta`: unconditional preservation of nilpotency
  and bound on nilpotency class for epimorphic localizations in `GrpCat.{u}`.
* `PaperLib.Group.isNilpotent_of_finite_of_isTransfinitelyNilpotent`,
  `PaperLib.Group.exists_terminalReflectionMonad_not_isTransfinitelyNilpotent`,
  `PaperLib.Group.exists_idempotentMonad_epi_not_isTransfinitelyNilpotent`: finite transfinitely
  nilpotent groups are nilpotent, and epimorphic idempotent (or terminal unique reflection)
  monads on `GrpCat.{u}` need not preserve transfinite nilpotency.
* `PaperLib.Group.instIsMulCommutativeFreeTwoReflectionObj`,
  `PaperLib.Group.instIsNilpotentFreeTwoReflectionObj`,
  `PaperLib.Group.instIsTransfinitelyNilpotentFreeTwoReflectionObj`,
  `PaperLib.Group.instNontrivialFreeTwoReflectionObjFreeTwo`: structural and nontriviality
  properties of the abelianization reflection on `F_2`.

## References

* E. Dror Farjoun, *Cellular Spaces, Null Spaces and Homotopy Localization*, Lecture Notes in
  Math. **1622**, Springer, 1996, `doi:10.1007/bfb0094429`.
* C. Casacuberta, *On structures preserved by idempotent transformations of groups and homotopy
  types*, Contemp. Math. **262**, AMS, 2000, pp. 39–68, `doi:10.1090/conm/262/04167`.
* A. K. Bousfield, *Homological localization towers for groups and Π-modules*, Mem. Amer. Math.
  Soc. **186** (1977), `doi:10.1090/memo/0186`.
* D. Akhtiamov, S. O. Ivanov, and F. Pavutnitskiy, *Right exact localizations of groups*,
  Israel J. Math. (2021), `doi:10.1007/s11856-021-2149-6`.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017.

## Tags

idempotent monad, orthogonal reflection, unique lifting property, f-local group, nilpotent group,
transfinite nilpotency, Farjoun conjecture
-/

public section

open scoped commutatorElement
open _root_.CategoryTheory _root_.CategoryTheory.Category
  _root_.CategoryTheory.Limits ZeroObject

namespace PaperLib

namespace CategoryTheory

universe v u

section PreliminaryLiftingAndMonads

variable {C : Type u} [Category.{v} C]

/-- Every monad whose unit components `T.η.app X` are epimorphisms is idempotent. -/
theorem Monad.IsIdempotent.of_epi_eta_app {T : _root_.CategoryTheory.Monad C}
    (h : ∀ X : C, Epi (T.η.app X)) : T.IsIdempotent := by
  refine _root_.CategoryTheory.Monad.IsIdempotent.of_η_app_eq_map_η fun X ↦ ?_
  have : Epi (T.η.app X) := h X
  exact (cancel_epi (T.η.app X)).mp (T.η.naturality (T.η.app X))

/-- In a category with a zero object `0`, a morphism `f : X ⟶ Y` has the unique left lifting
property against `default : A ⟶ (0 : C)` if and only if precomposition `g ↦ f ≫ g` is a bijection
`(Y ⟶ A) → (X ⟶ A)`. -/
theorem hasUniqueLiftingProperty_toZero_iff_bijective [HasZeroObject C] {X Y A : C}
    (f : X ⟶ Y) :
    HasUniqueLiftingProperty f (default : A ⟶ (0 : C)) ↔
      Function.Bijective (fun g : Y ⟶ A ↦ f ≫ g) := by
  refine ⟨fun h ↦ ⟨fun g₁ g₂ hg ↦ ?_, fun u ↦ ?_⟩, fun hb ↦ ?_⟩
  · have sq : CommSq (f ≫ g₁) f (default : A ⟶ (0 : C)) (default : Y ⟶ (0 : C)) :=
      ⟨HasZeroObject.to_zero_ext _ _⟩
    exact HasUniqueLiftingProperty.lift_eq_of_fac sq g₁ g₂
      rfl (HasZeroObject.to_zero_ext _ _) hg.symm (HasZeroObject.to_zero_ext _ _)
  · have sq : CommSq u f (default : A ⟶ (0 : C)) (default : Y ⟶ (0 : C)) :=
      ⟨HasZeroObject.to_zero_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · rw [hasUniqueLiftingProperty_iff]
    intro u v _
    obtain ⟨l, hl⟩ := hb.2 u
    exact ⟨l, ⟨hl, HasZeroObject.to_zero_ext _ _⟩, fun l' ⟨hl', _⟩ ↦ hb.1 (hl'.trans hl.symm)⟩

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty (single prop_single)

/-- A morphism `i` belongs to `(single p).ullp` if and only if `HasUniqueLiftingProperty i p`
holds. -/
@[simp]
theorem mem_ullp_single_iff {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y} :
    (single p).ullp i ↔ HasUniqueLiftingProperty i p :=
  ⟨fun hi ↦ hi p (prop_single p), fun _ _ _ _ ⟨⟨⟩⟩ ↦ inferInstance⟩

/-- A morphism `p` belongs to `(single i).urlp` if and only if `HasUniqueLiftingProperty i p`
holds. -/
@[simp]
theorem mem_urlp_single_iff {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y} :
    (single i).urlp p ↔ HasUniqueLiftingProperty i p :=
  ⟨fun hp ↦ hp i (prop_single i), fun _ _ _ _ ⟨⟨⟩⟩ ↦ inferInstance⟩

end MorphismProperty

end PreliminaryLiftingAndMonads

namespace MorphismProperty

section TerminalUniqueReflection

variable {C : Type u} [Category.{v} C] [HasZeroObject C]

/-- A morphism property `W` on a category `C` with a zero object admits terminal unique
reflections if every object `X : C` admits a morphism `η : X ⟶ LX` in `W.urlp.ullp` whose
target `LX` has its unique terminal map `default : LX ⟶ (0 : C)` in `W.urlp`. -/
class HasTerminalUniqueReflection (W : _root_.CategoryTheory.MorphismProperty C) : Prop where
  /-- Existence of a `(W.urlp.ullp, W.urlp)`-reflection of `X ⟶ 0` for every `X : C`. -/
  exists_reflection (X : C) :
    ∃ (LX : C) (η : X ⟶ LX), W.urlp.ullp η ∧ W.urlp (default : LX ⟶ (0 : C))

/-- Equational characterization of
`PaperLib.CategoryTheory.MorphismProperty.HasTerminalUniqueReflection`. -/
@[grind =]
theorem hasTerminalUniqueReflection_iff (W : _root_.CategoryTheory.MorphismProperty C) :
    HasTerminalUniqueReflection W ↔
      ∀ X : C, ∃ (LX : C) (η : X ⟶ LX), W.urlp.ullp η ∧ W.urlp (default : LX ⟶ (0 : C)) :=
  ⟨fun h ↦ h.exists_reflection, fun h ↦ ⟨h⟩⟩

/-- Whenever `(W.urlp.ullp, W.urlp)` admits factorizations of all morphisms in `C`, `W` admits
terminal unique reflections by factoring each terminal morphism `default : X ⟶ (0 : C)`. -/
instance instHasTerminalUniqueReflectionOfHasFactorization
    (W : _root_.CategoryTheory.MorphismProperty C)
    [_root_.CategoryTheory.MorphismProperty.HasFactorization W.urlp.ullp W.urlp] :
    HasTerminalUniqueReflection W where
  exists_reflection X :=
    let d := _root_.CategoryTheory.MorphismProperty.factorizationData
      W.urlp.ullp W.urlp (default : X ⟶ (0 : C))
    ⟨d.Z, d.i, d.hi, HasZeroObject.to_zero_ext d.p default ▸ d.hp⟩

private noncomputable def liftToZeroLocal {W : _root_.CategoryTheory.MorphismProperty C}
    {U V Z : C} (i : U ⟶ V) (hi : W.urlp.ullp i) (hZ : W.urlp (default : Z ⟶ (0 : C)))
    (g : U ⟶ Z) : V ⟶ Z :=
  have : HasUniqueLiftingProperty i (default : Z ⟶ (0 : C)) := hi _ hZ
  (⟨HasZeroObject.to_zero_ext _ _⟩ :
    CommSq g i (default : Z ⟶ (0 : C)) (default : V ⟶ (0 : C))).lift

private lemma comp_liftToZeroLocal {W : _root_.CategoryTheory.MorphismProperty C}
    {U V Z : C} (i : U ⟶ V) (hi : W.urlp.ullp i) (hZ : W.urlp (default : Z ⟶ (0 : C)))
    (g : U ⟶ Z) : i ≫ liftToZeroLocal i hi hZ g = g := by
  have : HasUniqueLiftingProperty i (default : Z ⟶ (0 : C)) := hi _ hZ
  exact (⟨HasZeroObject.to_zero_ext _ _⟩ :
    CommSq g i (default : Z ⟶ (0 : C)) (default : V ⟶ (0 : C))).fac_left

private lemma hom_ext_of_ullp_toZero {W : _root_.CategoryTheory.MorphismProperty C}
    {U V Z : C} {i : U ⟶ V} (hi : W.urlp.ullp i) (hZ : W.urlp (default : Z ⟶ (0 : C)))
    {u v : V ⟶ Z} (h : i ≫ u = i ≫ v) : u = v := by
  have : HasUniqueLiftingProperty i (default : Z ⟶ (0 : C)) := hi _ hZ
  exact HasUniqueLiftingProperty.lift_eq_of_fac
    (⟨HasZeroObject.to_zero_ext _ _⟩ :
      CommSq (i ≫ u) i (default : Z ⟶ (0 : C)) (default : V ⟶ (0 : C)))
    u v rfl (HasZeroObject.to_zero_ext _ _) h.symm (HasZeroObject.to_zero_ext _ _)

private noncomputable def reflObj (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) : C :=
  (HasTerminalUniqueReflection.exists_reflection (W := W) X).choose

private noncomputable def reflUnit (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) : X ⟶ reflObj W X :=
  (HasTerminalUniqueReflection.exists_reflection (W := W) X).choose_spec.choose

private lemma reflUnit_mem (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) : W.urlp.ullp (reflUnit W X) :=
  (HasTerminalUniqueReflection.exists_reflection (W := W) X).choose_spec.choose_spec.1

private lemma reflToZero_mem (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) : W.urlp (default : reflObj W X ⟶ (0 : C)) :=
  (HasTerminalUniqueReflection.exists_reflection (W := W) X).choose_spec.choose_spec.2

private noncomputable def reflMap (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] {X Y : C} (f : X ⟶ Y) : reflObj W X ⟶ reflObj W Y :=
  liftToZeroLocal (reflUnit W X) (reflUnit_mem W X) (reflToZero_mem W Y) (f ≫ reflUnit W Y)

private lemma reflUnit_comp_reflMap (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] {X Y : C} (f : X ⟶ Y) :
    reflUnit W X ≫ reflMap W f = f ≫ reflUnit W Y :=
  comp_liftToZeroLocal (reflUnit W X) (reflUnit_mem W X) (reflToZero_mem W Y) (f ≫ reflUnit W Y)

private noncomputable def reflMul (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) : reflObj W (reflObj W X) ⟶ reflObj W X :=
  liftToZeroLocal (reflUnit W (reflObj W X)) (reflUnit_mem W (reflObj W X))
    (reflToZero_mem W X) (𝟙 (reflObj W X))

private lemma reflUnit_comp_reflMul (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    reflUnit W (reflObj W X) ≫ reflMul W X = 𝟙 (reflObj W X) :=
  comp_liftToZeroLocal (reflUnit W (reflObj W X)) (reflUnit_mem W (reflObj W X))
    (reflToZero_mem W X) (𝟙 (reflObj W X))

private lemma reflUnit_obj_eq_reflMap_reflUnit (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    reflUnit W (reflObj W X) = reflMap W (reflUnit W X) :=
  hom_ext_of_ullp_toZero (reflUnit_mem W X) (reflToZero_mem W (reflObj W X))
    (reflUnit_comp_reflMap W (reflUnit W X)).symm

private lemma reflMul_comp_reflUnit (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    reflMul W X ≫ reflUnit W (reflObj W X) = 𝟙 (reflObj W (reflObj W X)) := by
  refine hom_ext_of_ullp_toZero (reflUnit_mem W (reflObj W X)) (reflToZero_mem W (reflObj W X)) ?_
  rw [← assoc, reflUnit_comp_reflMul, id_comp, comp_id]

private lemma reflMul_naturality_eq {W : _root_.CategoryTheory.MorphismProperty C}
    [HasTerminalUniqueReflection W] {X Y : C} (f : X ⟶ Y) :
    reflMap W (reflMap W f) ≫ reflMul W Y = reflMul W X ≫ reflMap W f := by
  refine hom_ext_of_ullp_toZero (reflUnit_mem W (reflObj W X)) (reflToZero_mem W Y) ?_
  rw [← assoc, reflUnit_comp_reflMap, assoc, reflUnit_comp_reflMul, comp_id,
    ← assoc, reflUnit_comp_reflMul, id_comp]

private lemma reflMul_assoc_eq (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    reflMap W (reflMul W X) ≫ reflMul W X = reflMul W (reflObj W X) ≫ reflMul W X := by
  refine hom_ext_of_ullp_toZero (reflUnit_mem W (reflObj W (reflObj W X)))
    (reflToZero_mem W X) ?_
  rw [← assoc, reflUnit_comp_reflMap, assoc, reflUnit_comp_reflMul, comp_id,
    ← assoc, reflUnit_comp_reflMul, id_comp]

/-- The idempotent localization monad `(L, η, μ)` on `C` induced by
`[HasTerminalUniqueReflection W]` via unique diagonal lifting against `W`-local objects. -/
noncomputable def terminalReflectionMonad (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] : _root_.CategoryTheory.Monad C where
  obj := reflObj W
  map f := reflMap W f
  map_id X := by
    refine hom_ext_of_ullp_toZero (reflUnit_mem W X) (reflToZero_mem W X) ?_
    rw [reflUnit_comp_reflMap, id_comp, comp_id]
  map_comp {X Y Z} f g := by
    refine hom_ext_of_ullp_toZero (reflUnit_mem W X) (reflToZero_mem W Z) ?_
    calc
      reflUnit W X ≫ reflMap W (f ≫ g) = (f ≫ g) ≫ reflUnit W Z := reflUnit_comp_reflMap W _
      _ = f ≫ reflUnit W Y ≫ reflMap W g := by rw [assoc, reflUnit_comp_reflMap]
      _ = reflUnit W X ≫ reflMap W f ≫ reflMap W g := by
        rw [← assoc, ← reflUnit_comp_reflMap, assoc]
  η :=
    { app := reflUnit W
      naturality := fun _ _ f ↦ (reflUnit_comp_reflMap W f).symm }
  μ :=
    { app := reflMul W
      naturality := fun _ _ f ↦ reflMul_naturality_eq f }
  assoc := reflMul_assoc_eq W
  left_unit := reflUnit_comp_reflMul W
  right_unit X := by
    dsimp
    rw [← reflUnit_obj_eq_reflMap_reflUnit W X, reflUnit_comp_reflMul]

/-- Every unit component `(terminalReflectionMonad W).η.app X` belongs to `W.urlp.ullp`. -/
@[simp]
theorem terminalReflectionMonad_eta_mem_ullp_urlp (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    W.urlp.ullp ((terminalReflectionMonad W).η.app X) :=
  reflUnit_mem W X

/-- For every `X : C`, the unique terminal morphism from `(terminalReflectionMonad W).obj X` to
`(0 : C)` belongs to `W.urlp`. -/
@[simp]
theorem terminalReflectionMonad_toZero_mem_urlp (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    W.urlp (default : (terminalReflectionMonad W).obj X ⟶ (0 : C)) :=
  reflToZero_mem W X

/-- Morphisms from `(terminalReflectionMonad W).obj X` into a `W`-local object `A` are uniquely
determined by their precomposition with `(terminalReflectionMonad W).η.app X`. -/
theorem terminalReflectionMonad_hom_ext {W : _root_.CategoryTheory.MorphismProperty C}
    [HasTerminalUniqueReflection W] {X A : C} (hA : W.urlp (default : A ⟶ (0 : C)))
    {u v : (terminalReflectionMonad W).obj X ⟶ A}
    (h : (terminalReflectionMonad W).η.app X ≫ u =
      (terminalReflectionMonad W).η.app X ≫ v) : u = v :=
  hom_ext_of_ullp_toZero (terminalReflectionMonad_eta_mem_ullp_urlp W X) hA h

/-- Unique characterization of `(terminalReflectionMonad W).map f` by unit naturality. -/
theorem terminalReflectionMonad_map_eq_iff {W : _root_.CategoryTheory.MorphismProperty C}
    [HasTerminalUniqueReflection W] {X Y : C} (f : X ⟶ Y)
    (u : (terminalReflectionMonad W).obj X ⟶ (terminalReflectionMonad W).obj Y) :
    (terminalReflectionMonad W).map f = u ↔
      (terminalReflectionMonad W).η.app X ≫ u = f ≫ (terminalReflectionMonad W).η.app Y :=
  ⟨fun h ↦ h ▸ ((terminalReflectionMonad W).η.naturality f).symm, fun h ↦
    terminalReflectionMonad_hom_ext (terminalReflectionMonad_toZero_mem_urlp W Y)
      (((terminalReflectionMonad W).η.naturality f).symm.trans h.symm)⟩

/-- Unique characterization of `(terminalReflectionMonad W).μ.app X` as the retraction of
`(terminalReflectionMonad W).η.app ((terminalReflectionMonad W).obj X)`. -/
theorem terminalReflectionMonad_mu_app_eq_iff {W : _root_.CategoryTheory.MorphismProperty C}
    [HasTerminalUniqueReflection W] (X : C)
    (m : (terminalReflectionMonad W).obj ((terminalReflectionMonad W).obj X) ⟶
      (terminalReflectionMonad W).obj X) :
    (terminalReflectionMonad W).μ.app X = m ↔
      (terminalReflectionMonad W).η.app ((terminalReflectionMonad W).obj X) ≫ m =
        𝟙 ((terminalReflectionMonad W).obj X) :=
  ⟨fun h ↦ h ▸ (terminalReflectionMonad W).left_unit X, fun h ↦
    terminalReflectionMonad_hom_ext (terminalReflectionMonad_toZero_mem_urlp W X)
      (((terminalReflectionMonad W).left_unit X).trans h.symm)⟩

/-- Right-inverse identity `μ_X ≫ η_{L(X)} = 𝟙 (L(L(X)))` for
`terminalReflectionMonad W`. -/
@[reassoc (attr := simp)]
theorem terminalReflectionMonad_mu_comp_eta (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    (terminalReflectionMonad W).μ.app X ≫
      (terminalReflectionMonad W).η.app ((terminalReflectionMonad W).obj X) =
        𝟙 ((terminalReflectionMonad W).obj ((terminalReflectionMonad W).obj X)) :=
  reflMul_comp_reflUnit W X

/-- The localization monad `terminalReflectionMonad W` is idempotent. -/
instance instIsIdempotentTerminalReflectionMonad (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] : (terminalReflectionMonad W).IsIdempotent :=
  _root_.CategoryTheory.Monad.IsIdempotent.of_η_app_eq_map_η (reflUnit_obj_eq_reflMap_reflUnit W)

/-- For every `X : C`, `(terminalReflectionMonad W).η.app ((terminalReflectionMonad W).obj X)` is
an isomorphism. -/
theorem isIso_terminalReflectionMonad_eta_obj (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    IsIso ((terminalReflectionMonad W).η.app ((terminalReflectionMonad W).obj X)) :=
  inferInstance

/-- For every `X : C`, `(terminalReflectionMonad W).map ((terminalReflectionMonad W).η.app X)` is
an isomorphism. -/
theorem isIso_terminalReflectionMonad_map_eta (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    IsIso ((terminalReflectionMonad W).map ((terminalReflectionMonad W).η.app X)) :=
  inferInstance

/-- On `terminalReflectionMonad W`, the two morphisms `η_{L(X)}` and `L(η_X)` coincide for every
`X : C`. -/
theorem terminalReflectionMonad_eta_obj_eq_map_eta (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (X : C) :
    (terminalReflectionMonad W).η.app ((terminalReflectionMonad W).obj X) =
      (terminalReflectionMonad W).map ((terminalReflectionMonad W).η.app X) :=
  (terminalReflectionMonad W).η_app_obj_eq_map_η X

/-- Canonical comparison isomorphism `(terminalReflectionMonad W).obj X ≅ Y` induced by any
morphism `f : X ⟶ Y` with `f ∈ W.urlp.ullp` and `(default : Y ⟶ (0 : C)) ∈ W.urlp`. -/
noncomputable def terminalReflectionMonadObjIso (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] {X Y : C} (f : X ⟶ Y)
    (hf : W.urlp.ullp f) (hp : W.urlp (default : Y ⟶ (0 : C))) :
    (terminalReflectionMonad W).obj X ≅ Y where
  hom := liftToZeroLocal ((terminalReflectionMonad W).η.app X)
    (terminalReflectionMonad_eta_mem_ullp_urlp W X) hp f
  inv := liftToZeroLocal f hf (terminalReflectionMonad_toZero_mem_urlp W X)
    ((terminalReflectionMonad W).η.app X)
  hom_inv_id := by
    refine terminalReflectionMonad_hom_ext (terminalReflectionMonad_toZero_mem_urlp W X) ?_
    rw [← assoc, comp_liftToZeroLocal, comp_liftToZeroLocal, comp_id]
  inv_hom_id := by
    refine hom_ext_of_ullp_toZero hf hp ?_
    rw [← assoc, comp_liftToZeroLocal, comp_liftToZeroLocal, comp_id]

/-- Commutativity of `(terminalReflectionMonadObjIso W f hf hp).hom` with the monad unit. -/
@[reassoc (attr := simp)]
theorem comp_terminalReflectionMonadObjIso_hom (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] {X Y : C} (f : X ⟶ Y)
    (hf : W.urlp.ullp f) (hp : W.urlp (default : Y ⟶ (0 : C))) :
    (terminalReflectionMonad W).η.app X ≫ (terminalReflectionMonadObjIso W f hf hp).hom = f :=
  comp_liftToZeroLocal ((terminalReflectionMonad W).η.app X)
    (terminalReflectionMonad_eta_mem_ullp_urlp W X) hp f

/-- Commutativity of `(terminalReflectionMonadObjIso W f hf hp).inv` with `f`. -/
@[reassoc (attr := simp)]
theorem comp_terminalReflectionMonadObjIso_inv (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] {X Y : C} (f : X ⟶ Y)
    (hf : W.urlp.ullp f) (hp : W.urlp (default : Y ⟶ (0 : C))) :
    f ≫ (terminalReflectionMonadObjIso W f hf hp).inv = (terminalReflectionMonad W).η.app X :=
  comp_liftToZeroLocal f hf (terminalReflectionMonad_toZero_mem_urlp W X)
    ((terminalReflectionMonad W).η.app X)

/-- An object `A : C` is local for `terminalReflectionMonad W` if and only if its terminal map
`default : A ⟶ (0 : C)` belongs to `W.urlp`. -/
@[grind =]
theorem isLocalObj_terminalReflectionMonad_iff (W : _root_.CategoryTheory.MorphismProperty C)
    [HasTerminalUniqueReflection W] (A : C) :
    (terminalReflectionMonad W).isLocalObj A ↔ W.urlp (default : A ⟶ (0 : C)) := by
  rw [_root_.CategoryTheory.Monad.isLocalObj_iff]
  refine ⟨fun hIso ↦ ?_, fun hA ↦ ?_⟩
  · have hcomp : (default : A ⟶ (0 : C)) =
        (terminalReflectionMonad W).η.app A ≫
          (default : (terminalReflectionMonad W).obj A ⟶ (0 : C)) :=
      HasZeroObject.to_zero_ext _ _
    rw [hcomp]
    exact W.urlp.comp_mem _ _ (W.urlp_of_isIso ((terminalReflectionMonad W).η.app A))
      (terminalReflectionMonad_toZero_mem_urlp W A)
  · let e := terminalReflectionMonadObjIso W (𝟙 A) (W.urlp.ullp_of_isIso (𝟙 A)) hA
    have he : (terminalReflectionMonad W).η.app A ≫ e.hom = 𝟙 A :=
      comp_terminalReflectionMonadObjIso_hom W (𝟙 A) _ hA
    have he_inv : e.inv = (terminalReflectionMonad W).η.app A :=
      (id_comp e.inv).symm.trans
        (comp_terminalReflectionMonadObjIso_inv W (𝟙 A) (W.urlp.ullp_of_isIso (𝟙 A)) hA)
    exact ⟨e.hom, he, he_inv ▸ e.hom_inv_id⟩

end TerminalUniqueReflection

end MorphismProperty

end CategoryTheory

/-! ### `f`-Local Groups and the Concrete Abelianization Reflection on `GrpCat` -/

namespace GrpCat

open PaperLib.CategoryTheory
open PaperLib.CategoryTheory.MorphismProperty
open _root_.CategoryTheory.MorphismProperty (single prop_single)

universe u

section FLocal

/-- Given a morphism `f : X ⟶ Y` in `GrpCat.{u}`, a group `A : GrpCat.{u}` is `f`-local if its
terminal morphism `default : A ⟶ (0 : GrpCat.{u})` has the unique right lifting property against
`f`. -/
def IsFLocal {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) (A : _root_.GrpCat.{u}) : Prop :=
  HasUniqueLiftingProperty f (default : A ⟶ (0 : _root_.GrpCat.{u}))

/-- Logical characterization of `PaperLib.GrpCat.IsFLocal` via `HasUniqueLiftingProperty`. -/
@[grind =]
lemma isFLocal_iff {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) (A : _root_.GrpCat.{u}) :
    IsFLocal f A ↔ HasUniqueLiftingProperty f (default : A ⟶ (0 : _root_.GrpCat.{u})) := by
  exact Iff.rfl

/-- Characterization of `PaperLib.GrpCat.IsFLocal` using the trivial group homomorphism
`1 : A ⟶ (0 : GrpCat.{u})`. -/
theorem isFLocal_iff_hasUniqueLiftingProperty_one {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y)
    (A : _root_.GrpCat.{u}) :
    IsFLocal f A ↔ HasUniqueLiftingProperty f (1 : A ⟶ (0 : _root_.GrpCat.{u})) := by
  rw [isFLocal_iff, HasZeroObject.to_zero_ext (default : A ⟶ (0 : _root_.GrpCat.{u})) 1]

/-- A group `A` is `f`-local if and only if precomposition `g ↦ f ≫ g` is a bijection
`(Y ⟶ A) → (X ⟶ A)`. -/
theorem isFLocal_iff_bijective_precomp {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y)
    (A : _root_.GrpCat.{u}) :
    IsFLocal f A ↔ Function.Bijective (fun g : Y ⟶ A ↦ f ≫ g) :=
  hasUniqueLiftingProperty_toZero_iff_bijective f

/-- A group `A` is `f`-local if and only if `default : A ⟶ (0 : GrpCat.{u})` belongs to
`(single f).urlp`. -/
theorem isFLocal_iff_mem_urlp_single {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y)
    (A : _root_.GrpCat.{u}) :
    IsFLocal f A ↔ (single f).urlp (default : A ⟶ (0 : _root_.GrpCat.{u})) := by
  rw [isFLocal_iff, mem_urlp_single_iff]

end FLocal

section FreeTwoAbelianization

private def zTwoGenZero : ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ) :=
  (ULift.up (Multiplicative.ofAdd 1), 1)

private def zTwoGenOne : ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ) :=
  (1, ULift.up (Multiplicative.ofAdd 1))

private def zTwoPairHom {N : Type u} [Group N] (n₀ n₁ : N) (hc : Commute n₀ n₁) :
    (ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)) →* N where
  toFun p := n₀ ^ Multiplicative.toAdd p.1.down * n₁ ^ Multiplicative.toAdd p.2.down
  map_one' := by simp
  map_mul' p q := by
    change n₀ ^ (Multiplicative.toAdd p.1.down + Multiplicative.toAdd q.1.down) *
        n₁ ^ (Multiplicative.toAdd p.2.down + Multiplicative.toAdd q.2.down) = _
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (n₀ ^ Multiplicative.toAdd q.1.down),
      (hc.zpow_zpow _ _).eq, mul_assoc, ← mul_assoc]

private lemma zTwoPairHom_genZero {N : Type u} [Group N] (n₀ n₁ : N) (hc : Commute n₀ n₁) :
    zTwoPairHom n₀ n₁ hc zTwoGenZero = n₀ := by
  simp [zTwoPairHom, zTwoGenZero]

private lemma zTwoPairHom_genOne {N : Type u} [Group N] (n₀ n₁ : N) (hc : Commute n₀ n₁) :
    zTwoPairHom n₀ n₁ hc zTwoGenOne = n₁ := by
  simp [zTwoPairHom, zTwoGenOne]

private lemma zTwo_eq_zpow_mul_zpow
    (p : ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)) :
    zTwoGenZero ^ Multiplicative.toAdd p.1.down *
      zTwoGenOne ^ Multiplicative.toAdd p.2.down = p := by
  rcases p with ⟨⟨a⟩, ⟨b⟩⟩
  ext <;> simp [zTwoGenZero, zTwoGenOne, ← ofAdd_zsmul]

private def freeTwoPairHom {A : _root_.GrpCat.{u}} (a b : A) :
    _root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2))) ⟶ A :=
  _root_.GrpCat.ofHom (FreeGroup.lift fun i ↦ if i.down = 0 then a else b)

private lemma freeTwoPairHom_zero {A : _root_.GrpCat.{u}} (a b : A) :
    freeTwoPairHom a b (FreeGroup.of (ULift.up 0)) = a := by
  simp [freeTwoPairHom]

private lemma freeTwoPairHom_one {A : _root_.GrpCat.{u}} (a b : A) :
    freeTwoPairHom a b (FreeGroup.of (ULift.up 1)) = b := by
  simp [freeTwoPairHom]

/-- Canonical abelianization morphism in `GrpCat.{u}` from the free group on two generators
`FreeGroup (ULift.{u} (Fin 2))` onto `ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)`,
sending generator `0` to `(ofAdd 1, 1)` and generator `1` to `(1, ofAdd 1)`. -/
def freeTwoAbelianizationHom :
    _root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2))) ⟶
      _root_.GrpCat.of (ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)) :=
  _root_.GrpCat.ofHom <| FreeGroup.lift fun i ↦
    if i.down = 0 then
      (ULift.up (Multiplicative.ofAdd 1), 1)
    else
      (1, ULift.up (Multiplicative.ofAdd 1))

/-- Evaluation of `PaperLib.GrpCat.freeTwoAbelianizationHom` on the first free generator
`ULift.up 0`. -/
@[simp, grind =]
theorem freeTwoAbelianizationHom_of_zero :
    freeTwoAbelianizationHom.{u} (FreeGroup.of (ULift.up 0)) =
      (ULift.up (Multiplicative.ofAdd 1), 1) := by
  simp [freeTwoAbelianizationHom]

/-- Evaluation of `PaperLib.GrpCat.freeTwoAbelianizationHom` on the second free generator
`ULift.up 1`. -/
@[simp, grind =]
theorem freeTwoAbelianizationHom_of_one :
    freeTwoAbelianizationHom.{u} (FreeGroup.of (ULift.up 1)) =
      (1, ULift.up (Multiplicative.ofAdd 1)) := by
  simp [freeTwoAbelianizationHom]

private lemma freeTwoAbelianizationHom_comp_apply_genZero {A : _root_.GrpCat.{u}}
    (g : _root_.GrpCat.of (ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)) ⟶ A) :
    (freeTwoAbelianizationHom.{u} ≫ g) (FreeGroup.of (ULift.up 0)) = g.hom zTwoGenZero := by
  rw [_root_.GrpCat.comp_apply, freeTwoAbelianizationHom_of_zero]
  rfl

private lemma freeTwoAbelianizationHom_comp_apply_genOne {A : _root_.GrpCat.{u}}
    (g : _root_.GrpCat.of (ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)) ⟶ A) :
    (freeTwoAbelianizationHom.{u} ≫ g) (FreeGroup.of (ULift.up 1)) = g.hom zTwoGenOne := by
  rw [_root_.GrpCat.comp_apply, freeTwoAbelianizationHom_of_one]
  rfl

/-- `PaperLib.GrpCat.freeTwoAbelianizationHom` is surjective. -/
theorem surjective_freeTwoAbelianizationHom :
    Function.Surjective freeTwoAbelianizationHom.{u} := by
  intro p
  refine ⟨FreeGroup.of (ULift.up 0) ^ Multiplicative.toAdd p.1.down *
    FreeGroup.of (ULift.up 1) ^ Multiplicative.toAdd p.2.down, ?_⟩
  change freeTwoAbelianizationHom.{u}.hom _ = p
  rw [map_mul, map_zpow, map_zpow]
  change freeTwoAbelianizationHom.{u} (FreeGroup.of (ULift.up 0)) ^ _ *
    freeTwoAbelianizationHom.{u} (FreeGroup.of (ULift.up 1)) ^ _ = p
  rw [freeTwoAbelianizationHom_of_zero, freeTwoAbelianizationHom_of_one]
  exact zTwo_eq_zpow_mul_zpow p

/-- `PaperLib.GrpCat.freeTwoAbelianizationHom` is an epimorphism in `GrpCat.{u}`. -/
instance instEpiFreeTwoAbelianizationHom : Epi freeTwoAbelianizationHom.{u} :=
  (_root_.GrpCat.epi_iff_surjective _).mpr surjective_freeTwoAbelianizationHom

/-- A group `A : GrpCat.{u}` is `freeTwoAbelianizationHom`-local if and only if `A` is
commutative (`IsMulCommutative A`). -/
theorem isFLocal_freeTwoAbelianizationHom_iff (A : _root_.GrpCat.{u}) :
    IsFLocal freeTwoAbelianizationHom.{u} A ↔ IsMulCommutative A := by
  rw [isFLocal_iff_bijective_precomp]
  refine ⟨fun ⟨_, hsurj⟩ ↦ ⟨⟨fun a b ↦ ?_⟩⟩, fun hcomm ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨g, (hg : freeTwoAbelianizationHom.{u} ≫ g = freeTwoPairHom a b)⟩ :=
      hsurj (freeTwoPairHom a b)
    have ha : g.hom zTwoGenZero = a := by
      rw [← freeTwoAbelianizationHom_comp_apply_genZero, hg, freeTwoPairHom_zero]
    have hb : g.hom zTwoGenOne = b := by
      rw [← freeTwoAbelianizationHom_comp_apply_genOne, hg, freeTwoPairHom_one]
    calc
      a * b = g.hom zTwoGenZero * g.hom zTwoGenOne := by rw [← ha, ← hb]
      _ = g.hom (zTwoGenZero * zTwoGenOne) := (g.hom.map_mul _ _).symm
      _ = g.hom (zTwoGenOne * zTwoGenZero) := by rw [mul_comm zTwoGenZero zTwoGenOne]
      _ = g.hom zTwoGenOne * g.hom zTwoGenZero := g.hom.map_mul _ _
      _ = b * a := by rw [ha, hb]
  · intro g₁ g₂ (hg : freeTwoAbelianizationHom.{u} ≫ g₁ = freeTwoAbelianizationHom.{u} ≫ g₂)
    have h0 : g₁.hom zTwoGenZero = g₂.hom zTwoGenZero := by
      rw [← freeTwoAbelianizationHom_comp_apply_genZero, hg,
        freeTwoAbelianizationHom_comp_apply_genZero]
    have h1 : g₁.hom zTwoGenOne = g₂.hom zTwoGenOne := by
      rw [← freeTwoAbelianizationHom_comp_apply_genOne, hg,
        freeTwoAbelianizationHom_comp_apply_genOne]
    ext p
    rw [← zTwo_eq_zpow_mul_zpow p]
    rw [map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow, h0, h1]
  · intro u
    let a : A := u (FreeGroup.of (ULift.up 0))
    let b : A := u (FreeGroup.of (ULift.up 1))
    have hab : Commute a b := mul_comm' a b
    refine ⟨_root_.GrpCat.ofHom (zTwoPairHom a b hab), ?_⟩
    change freeTwoAbelianizationHom.{u} ≫ _root_.GrpCat.ofHom (zTwoPairHom a b hab) = u
    apply _root_.GrpCat.hom_ext
    apply FreeGroup.ext_hom
    intro ⟨i⟩
    fin_cases i
    · change (freeTwoAbelianizationHom.{u} ≫ _root_.GrpCat.ofHom (zTwoPairHom a b hab))
          (FreeGroup.of (ULift.up 0)) = a
      rw [freeTwoAbelianizationHom_comp_apply_genZero]
      exact zTwoPairHom_genZero a b hab
    · change (freeTwoAbelianizationHom.{u} ≫ _root_.GrpCat.ofHom (zTwoPairHom a b hab))
          (FreeGroup.of (ULift.up 1)) = b
      rw [freeTwoAbelianizationHom_comp_apply_genOne]
      exact zTwoPairHom_genOne a b hab

private lemma commutatorElement_eq_one_of_mem_urlp_freeTwo {M N : _root_.GrpCat.{u}} {p : M ⟶ N}
    (hp : (single freeTwoAbelianizationHom.{u}).urlp p)
    {m₀ m₁ : M} (hpm : p ⁅m₀, m₁⁆ = 1) : ⁅m₀, m₁⁆ = 1 := by
  have : HasUniqueLiftingProperty freeTwoAbelianizationHom.{u} p :=
    mem_urlp_single_iff.mp hp
  have hcomm_p : Commute (p m₀) (p m₁) := by
    rw [Commute, SemiconjBy, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact hpm
  let u := freeTwoPairHom m₀ m₁
  let v : _root_.GrpCat.of (ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)) ⟶ N :=
    _root_.GrpCat.ofHom (zTwoPairHom (p m₀) (p m₁) hcomm_p)
  have sq : CommSq u freeTwoAbelianizationHom.{u} p v := by
    refine ⟨_root_.GrpCat.hom_ext ?_⟩
    apply FreeGroup.ext_hom
    intro ⟨i⟩
    fin_cases i
    · change p (u (FreeGroup.of (ULift.up 0))) =
        v (freeTwoAbelianizationHom.{u} (FreeGroup.of (ULift.up 0)))
      rw [freeTwoPairHom_zero, freeTwoAbelianizationHom_of_zero]
      exact (zTwoPairHom_genZero (p m₀) (p m₁) hcomm_p).symm
    · change p (u (FreeGroup.of (ULift.up 1))) =
        v (freeTwoAbelianizationHom.{u} (FreeGroup.of (ULift.up 1)))
      rw [freeTwoPairHom_one, freeTwoAbelianizationHom_of_one]
      exact (zTwoPairHom_genOne (p m₀) (p m₁) hcomm_p).symm
  have hm₀ : sq.lift.hom zTwoGenZero = m₀ := by
    rw [← freeTwoAbelianizationHom_comp_apply_genZero, sq.fac_left, freeTwoPairHom_zero]
  have hm₁ : sq.lift.hom zTwoGenOne = m₁ := by
    rw [← freeTwoAbelianizationHom_comp_apply_genOne, sq.fac_left, freeTwoPairHom_one]
  rw [← hm₀, ← hm₁, ← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr
    (mul_comm zTwoGenZero zTwoGenOne), map_one]

private lemma abelianizationOf_mem_ullp_urlp_freeTwo (G : _root_.GrpCat.{u}) :
    (single freeTwoAbelianizationHom.{u}).urlp.ullp
      (_root_.GrpCat.ofHom (@_root_.Group.Abelianization.of G _)) := by
  rw [_root_.CategoryTheory.MorphismProperty.mem_ullp_iff]
  intro M N p hp
  let q : G ⟶ _root_.GrpCat.of (_root_.Group.Abelianization G) :=
    _root_.GrpCat.ofHom (@_root_.Group.Abelianization.of G _)
  have : Epi q := (_root_.GrpCat.epi_iff_surjective q).mpr QuotientGroup.mk_surjective
  have : HasLiftingProperty q p := by
    refine ⟨fun {f g} sq ↦ ?_⟩
    have hker : commutator G ≤ f.hom.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
      refine commutatorElement_eq_one_of_mem_urlp_freeTwo hp ?_
      have hsq := ConcreteCategory.congr_hom sq.w ⁅x, y⁆
      change p (f.hom ⁅x, y⁆) = g (_root_.Group.Abelianization.of ⁅x, y⁆) at hsq
      rw [map_commutatorElement] at hsq
      have hab : _root_.Group.Abelianization.of ⁅x, y⁆ =
          (1 : _root_.Group.Abelianization G) := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm _ _
      rw [hsq, hab, map_one]
    let l : _root_.GrpCat.of (_root_.Group.Abelianization G) ⟶ M :=
      _root_.GrpCat.ofHom (QuotientGroup.lift (commutator G) f.hom
        fun _ hx ↦ MonoidHom.mem_ker.mp (hker hx))
    have hfac_l : q ≫ l = f := _root_.GrpCat.ext fun _ ↦ rfl
    have hfac_r : l ≫ p = g :=
      (cancel_epi q).mp (by rw [← Category.assoc, hfac_l, sq.w])
    exact ⟨⟨{ l := l, fac_left := hfac_l, fac_right := hfac_r }⟩⟩
  exact HasUniqueLiftingProperty.of_epi q p

/-- The singleton morphism property generated by `PaperLib.GrpCat.freeTwoAbelianizationHom` admits
terminal unique reflections on `GrpCat.{u}`, realized by the abelianization quotient
`G ⟶ Gᵃᵇ`. -/
instance instHasTerminalUniqueReflectionFreeTwoAbelianizationHom :
    HasTerminalUniqueReflection (single freeTwoAbelianizationHom.{u}) where
  exists_reflection G :=
    ⟨_root_.GrpCat.of (_root_.Group.Abelianization G),
      _root_.GrpCat.ofHom (@_root_.Group.Abelianization.of G _),
      abelianizationOf_mem_ullp_urlp_freeTwo G,
      (isFLocal_iff_mem_urlp_single freeTwoAbelianizationHom.{u}
        (_root_.GrpCat.of (_root_.Group.Abelianization G))).mp
        ((isFLocal_freeTwoAbelianizationHom_iff
          (_root_.GrpCat.of (_root_.Group.Abelianization G))).mpr inferInstance)⟩

/-- For every `G : GrpCat.{u}`, the reflected object of `G` under the terminal reflection monad of
`{freeTwoAbelianizationHom}` is canonically isomorphic in `GrpCat.{u}` to `Abelianization G`. -/
noncomputable def freeTwoReflectionObjIsoAbelianization (G : _root_.GrpCat.{u}) :
    (terminalReflectionMonad (single freeTwoAbelianizationHom.{u})).obj G ≅
      _root_.GrpCat.of (_root_.Group.Abelianization G) :=
  terminalReflectionMonadObjIso (single freeTwoAbelianizationHom.{u})
    (_root_.GrpCat.ofHom (@_root_.Group.Abelianization.of G _))
    (abelianizationOf_mem_ullp_urlp_freeTwo G)
    ((isFLocal_iff_mem_urlp_single freeTwoAbelianizationHom.{u}
      (_root_.GrpCat.of (_root_.Group.Abelianization G))).mp
      ((isFLocal_freeTwoAbelianizationHom_iff
        (_root_.GrpCat.of (_root_.Group.Abelianization G))).mpr inferInstance))

/-- Commutativity of `freeTwoReflectionObjIsoAbelianization.hom` with the monad unit. -/
@[reassoc (attr := simp)]
theorem comp_freeTwoReflectionObjIsoAbelianization_hom (G : _root_.GrpCat.{u}) :
    (terminalReflectionMonad (single freeTwoAbelianizationHom.{u})).η.app G ≫
        (freeTwoReflectionObjIsoAbelianization G).hom =
      _root_.GrpCat.ofHom (@_root_.Group.Abelianization.of G _) :=
  comp_terminalReflectionMonadObjIso_hom _ _ _ _

/-- Commutativity of `freeTwoReflectionObjIsoAbelianization.inv` with `Abelianization.of`. -/
@[reassoc (attr := simp)]
theorem comp_freeTwoReflectionObjIsoAbelianization_inv (G : _root_.GrpCat.{u}) :
    _root_.GrpCat.ofHom (@_root_.Group.Abelianization.of G _) ≫
        (freeTwoReflectionObjIsoAbelianization G).inv =
      (terminalReflectionMonad (single freeTwoAbelianizationHom.{u})).η.app G :=
  comp_terminalReflectionMonadObjIso_inv _ _ _ _

/-- The reflected object of `FreeGroup (ULift.{u} (Fin 2))` under the terminal reflection monad of
`{freeTwoAbelianizationHom}` is canonically isomorphic in `GrpCat.{u}` to
`ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)`. -/
noncomputable def freeTwoReflectionObjFreeTwoIso :
    (terminalReflectionMonad (single freeTwoAbelianizationHom.{u})).obj
        (_root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2)))) ≅
      _root_.GrpCat.of (ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)) :=
  terminalReflectionMonadObjIso (single freeTwoAbelianizationHom.{u})
    freeTwoAbelianizationHom.{u}
    ((single freeTwoAbelianizationHom.{u}).le_ullp_urlp _ (prop_single _))
    ((isFLocal_iff_mem_urlp_single freeTwoAbelianizationHom.{u} _).mp
      ((isFLocal_freeTwoAbelianizationHom_iff _).mpr inferInstance))

/-- Commutativity of `freeTwoReflectionObjFreeTwoIso.hom` with the monad unit. -/
@[reassoc (attr := simp)]
theorem comp_freeTwoReflectionObjFreeTwoIso_hom :
    (terminalReflectionMonad (single freeTwoAbelianizationHom.{u})).η.app
        (_root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2)))) ≫
        freeTwoReflectionObjFreeTwoIso.{u}.hom =
      freeTwoAbelianizationHom.{u} :=
  comp_terminalReflectionMonadObjIso_hom _ _ _ _

/-- Commutativity of `freeTwoReflectionObjFreeTwoIso.inv` with `freeTwoAbelianizationHom`. -/
@[reassoc (attr := simp)]
theorem comp_freeTwoReflectionObjFreeTwoIso_inv :
    freeTwoAbelianizationHom.{u} ≫ freeTwoReflectionObjFreeTwoIso.{u}.inv =
      (terminalReflectionMonad (single freeTwoAbelianizationHom.{u})).η.app
        (_root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2)))) :=
  comp_terminalReflectionMonadObjIso_inv _ _ _ _

end FreeTwoAbelianization

end GrpCat

/-! ### Farjoun's Nilpotent Group Localization Conjecture and Epimorphic Localizations -/

namespace Group

open PaperLib.CategoryTheory
open PaperLib.CategoryTheory.MorphismProperty
open _root_.CategoryTheory.MorphismProperty (single ofHoms ofHoms_iff mem_urlp_iff le_ullp_urlp)

universe u

/-- **Farjoun's Nilpotent Group Localization Conjecture** (Farjoun 1996, *Cellular Spaces, Null
Spaces and Homotopy Localization*, LNM 1622; Casacuberta 2000, Contemp. Math. 262, 39–68; proved
for finite nilpotent groups by Libman 2000, J. Pure Appl. Algebra 148, 271–274): every idempotent
monad `L` on `GrpCat.{u}` preserves nilpotent groups. -/
def FarjounNilpotentLocalizationConjecture : Prop :=
  ∀ (L : _root_.CategoryTheory.Monad _root_.GrpCat.{u}) [L.IsIdempotent]
    (H : _root_.GrpCat.{u}) [_root_.Group.IsNilpotent H], _root_.Group.IsNilpotent (L.obj H)

/-- Logical characterization of `PaperLib.Group.FarjounNilpotentLocalizationConjecture`. -/
@[grind =]
lemma farjounNilpotentLocalizationConjecture_iff :
    FarjounNilpotentLocalizationConjecture.{u} ↔
      ∀ (L : _root_.CategoryTheory.Monad _root_.GrpCat.{u}) [L.IsIdempotent]
        (H : _root_.GrpCat.{u}) [_root_.Group.IsNilpotent H],
          _root_.Group.IsNilpotent (L.obj H) := by
  exact Iff.rfl

/-- Conditional specialization of `PaperLib.Group.FarjounNilpotentLocalizationConjecture` to the
idempotent monad `terminalReflectionMonad W` of any morphism property `W` on `GrpCat.{u}` admitting
terminal unique reflections. -/
theorem isNilpotent_terminalReflectionMonad_of_conjecture
    (h : FarjounNilpotentLocalizationConjecture.{u})
    (W : _root_.CategoryTheory.MorphismProperty _root_.GrpCat.{u})
    [HasTerminalUniqueReflection W]
    (H : _root_.GrpCat.{u}) [_root_.Group.IsNilpotent H] :
    _root_.Group.IsNilpotent ((terminalReflectionMonad W).obj H) :=
  h (terminalReflectionMonad W) H

/-- Unconditional epimorphic localization theorem at a nilpotent group `H`: if `L` is a monad on
`GrpCat.{u}` whose unit `L.η.app H` at `H` is an epimorphism, then `L.obj H` is nilpotent. -/
theorem isNilpotent_monad_obj_of_epi_eta (L : _root_.CategoryTheory.Monad _root_.GrpCat.{u})
    (H : _root_.GrpCat.{u}) [_root_.Group.IsNilpotent H] [Epi (L.η.app H)] :
    _root_.Group.IsNilpotent (L.obj H) :=
  @_root_.Group.nilpotent_of_surjective H _ (L.obj H) _ ‹_›
    (L.η.app H).hom (_root_.GrpCat.surjective_of_epi (L.η.app H))

/-- When `L.η.app H` is an epimorphism in `GrpCat.{u}`, the nilpotency class of `L.obj H` is at
most that of the nilpotent group `H`. -/
theorem nilpotencyClass_monad_obj_le_of_epi_eta (L : _root_.CategoryTheory.Monad _root_.GrpCat.{u})
    (H : _root_.GrpCat.{u}) [_root_.Group.IsNilpotent H] [Epi (L.η.app H)] :
    _root_.Group.nilpotencyClass (L.obj H) ≤ _root_.Group.nilpotencyClass H :=
  @_root_.Group.nilpotencyClass_le_of_surjective H _ (L.obj H) _
    (L.η.app H).hom (_root_.GrpCat.surjective_of_epi (L.η.app H)) ‹_›

/-- Every epimorphic monad `L` on `GrpCat.{u}` (`∀ G, Epi (L.η.app G)`, automatically idempotent by
`PaperLib.CategoryTheory.Monad.IsIdempotent.of_epi_eta_app`) preserves nilpotent groups. -/
theorem isNilpotent_monad_obj_of_forall_epi_eta (L : _root_.CategoryTheory.Monad _root_.GrpCat.{u})
    (hL : ∀ G : _root_.GrpCat.{u}, Epi (L.η.app G))
    (H : _root_.GrpCat.{u}) [_root_.Group.IsNilpotent H] :
    _root_.Group.IsNilpotent (L.obj H) := by
  have : Epi (L.η.app H) := hL H
  exact isNilpotent_monad_obj_of_epi_eta L H

/-- Every finite transfinitely nilpotent group is nilpotent. -/
theorem isNilpotent_of_finite_of_isTransfinitelyNilpotent {G : Type u} [_root_.Group G]
    [Finite G] [_root_.Group.IsTransfinitelyNilpotent G] : _root_.Group.IsNilpotent G := by
  have hsub : ∃ m n : ℕ, m < n ∧
      (⊤ : _root_.Subgroup G).lowerCentralSeries m =
        (⊤ : _root_.Subgroup G).lowerCentralSeries n := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun n : ℕ ↦ (⊤ : _root_.Subgroup G).lowerCentralSeries n) := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (h a b hlt hab)
      · rfl
      · exact False.elim (h b a hgt hab.symm)
    exact not_injective_infinite_finite _ hinj
  obtain ⟨m, n, hmn, heq⟩ := hsub
  have hstab : (⊤ : _root_.Subgroup G).lowerCentralSeries (m + 1) =
      (⊤ : _root_.Subgroup G).lowerCentralSeries m := by
    refine le_antisymm
      (_root_.Subgroup.lowerCentralSeries_antitone (⊤ : _root_.Subgroup G) (Nat.le_succ m)) ?_
    rw [heq]
    exact _root_.Subgroup.lowerCentralSeries_antitone (⊤ : _root_.Subgroup G) hmn
  have hstabOrd : (⊤ : _root_.Subgroup G).transfiniteLowerCentral (((m : ℕ) : Ordinal.{u}) + 1) =
      (⊤ : _root_.Subgroup G).transfiniteLowerCentral (m : Ordinal.{u}) := by
    rw [← Nat.cast_succ, _root_.Subgroup.transfiniteLowerCentral_natCast,
      _root_.Subgroup.transfiniteLowerCentral_natCast, hstab]
  obtain ⟨α, hα⟩ := (_root_.Group.isTransfinitelyNilpotent_iff G).mp inferInstance
  have hbot : (⊤ : _root_.Subgroup G).lowerCentralSeries m = ⊥ := by
    rw [← _root_.Subgroup.transfiniteLowerCentral_natCast]
    rcases le_or_gt (m : Ordinal.{u}) α with hmα | hαm
    · rw [← _root_.Subgroup.transfiniteLowerCentral_eq_of_le_of_add_one_eq
        (⊤ : _root_.Subgroup G) hstabOrd hmα, hα]
    · exact le_bot_iff.mp (hα ▸ _root_.Subgroup.transfiniteLowerCentral_antitone
        (⊤ : _root_.Subgroup G) (le_of_lt hαm))
  exact _root_.Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨m, hbot⟩

private def resA5Kernel (G : Type u) [_root_.Group G] : _root_.Subgroup G :=
  ⨅ φ : G →* ULift.{u} (alternatingGroup (Fin 5)), φ.ker

private lemma resA5Kernel_normal (G : Type u) [_root_.Group G] : (resA5Kernel.{u} G).Normal := by
  refine ⟨fun n hn g ↦ _root_.Subgroup.mem_iInf.mpr fun φ ↦ ?_⟩
  have hφ : φ n = 1 := MonoidHom.mem_ker.mp (_root_.Subgroup.mem_iInf.mp hn φ)
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hφ, mul_one, mul_inv_cancel]

private def resA5Obj (G : _root_.GrpCat.{u}) : _root_.GrpCat.{u} :=
  let := resA5Kernel_normal.{u} G
  _root_.GrpCat.of (G ⧸ resA5Kernel.{u} G)

private def resA5Eta (G : _root_.GrpCat.{u}) : G ⟶ resA5Obj.{u} G :=
  let := resA5Kernel_normal.{u} G
  _root_.GrpCat.ofHom (QuotientGroup.mk' (resA5Kernel.{u} G))

private lemma surjective_resA5Eta (G : _root_.GrpCat.{u}) :
    Function.Surjective (resA5Eta.{u} G) := by
  let _ := resA5Kernel_normal.{u} G
  exact QuotientGroup.mk'_surjective (resA5Kernel.{u} G)

private lemma resA5Eta_hasUniqueLiftingProperty (X G : _root_.GrpCat.{u}) :
    HasUniqueLiftingProperty (resA5Eta.{u} X)
      (default : resA5Obj.{u} G ⟶ (0 : _root_.GrpCat.{u})) := by
  let _ := resA5Kernel_normal.{u} X
  let _ := resA5Kernel_normal.{u} G
  rw [hasUniqueLiftingProperty_toZero_iff_bijective]
  have hEpi : Epi (resA5Eta.{u} X) :=
    (_root_.GrpCat.epi_iff_surjective _).mpr (surjective_resA5Eta.{u} X)
  refine ⟨fun f₁ f₂ hf ↦ (cancel_epi (resA5Eta.{u} X)).mp hf, fun u ↦ ?_⟩
  have hker : resA5Kernel.{u} X ≤ u.hom.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    obtain ⟨g, hg⟩ := surjective_resA5Eta.{u} G (u x)
    suffices hgker : g ∈ resA5Kernel.{u} G by
      rw [← hg]
      exact (QuotientGroup.eq_one_iff g).mpr hgker
    rw [resA5Kernel, _root_.Subgroup.mem_iInf]
    intro φ
    rw [MonoidHom.mem_ker]
    let φbar : (G ⧸ resA5Kernel.{u} G) →* ULift.{u} (alternatingGroup (Fin 5)) :=
      QuotientGroup.lift (resA5Kernel.{u} G) φ fun _ h ↦
        MonoidHom.mem_ker.mp (_root_.Subgroup.mem_iInf.mp h φ)
    have hψ : (φbar.comp u.hom) x = 1 :=
      MonoidHom.mem_ker.mp (_root_.Subgroup.mem_iInf.mp hx (φbar.comp u.hom))
    have hEq : φ g = (φbar.comp u.hom) x := by
      change φ g = φbar (u x)
      rw [← hg]
      exact (QuotientGroup.lift_mk' (resA5Kernel.{u} G) _ g).symm
    exact hEq.trans hψ
  refine ⟨_root_.GrpCat.ofHom (QuotientGroup.lift (resA5Kernel.{u} X) u.hom hker), ?_⟩
  exact _root_.GrpCat.ext fun x ↦ QuotientGroup.lift_mk' (resA5Kernel.{u} X) hker x

private lemma resA5Obj_toZero_mem_urlp (G : _root_.GrpCat.{u}) :
    (ofHoms resA5Eta.{u}).urlp (default : resA5Obj.{u} G ⟶ (0 : _root_.GrpCat.{u})) := by
  rw [mem_urlp_iff]
  rintro A B g hg
  induction hg with
  | mk X => exact resA5Eta_hasUniqueLiftingProperty.{u} X G

private lemma resA5_hasTerminalUniqueReflection :
    HasTerminalUniqueReflection (ofHoms resA5Eta.{u}) where
  exists_reflection G :=
    ⟨resA5Obj.{u} G, resA5Eta.{u} G,
      le_ullp_urlp _ _ ((ofHoms_iff resA5Eta.{u} (resA5Eta.{u} G)).mpr ⟨G, rfl⟩),
      resA5Obj_toZero_mem_urlp.{u} G⟩

private lemma resA5Obj_finite_freeGroup :
    Finite (resA5Obj.{u}
      (_root_.GrpCat.of (FreeGroup (ULift.{u} (alternatingGroup (Fin 5)))))) := by
  let S := ULift.{u} (alternatingGroup (Fin 5))
  let H := FreeGroup S
  let _ := resA5Kernel_normal.{u} H
  let eval : (H ⧸ resA5Kernel.{u} H) → ((H →* S) → S) :=
    Quotient.lift (fun x φ ↦ φ x) fun a b hab ↦ by
      funext φ
      have hmem : a⁻¹ * b ∈ resA5Kernel.{u} H := (QuotientGroup.leftRel_apply).mp hab
      have hφ : φ (a⁻¹ * b) = 1 := MonoidHom.mem_ker.mp (_root_.Subgroup.mem_iInf.mp hmem φ)
      rw [map_mul, map_inv, inv_mul_eq_one] at hφ
      exact hφ
  have hinj : Function.Injective eval := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) hq
    change (QuotientGroup.mk a : H ⧸ resA5Kernel.{u} H) = QuotientGroup.mk b
    rw [QuotientGroup.eq, resA5Kernel, _root_.Subgroup.mem_iInf]
    intro φ
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact congrFun hab φ
  have hS : Finite S := inferInstance
  have hHom : Finite (H →* S) := Finite.of_equiv (S → S) FreeGroup.lift
  exact Finite.of_injective eval hinj

private lemma resA5Obj_not_isTransfinitelyNilpotent_freeGroup :
    ¬ _root_.Group.IsTransfinitelyNilpotent
      (resA5Obj.{u} (_root_.GrpCat.of (FreeGroup (ULift.{u} (alternatingGroup (Fin 5)))))) := by
  intro htn
  let S := ULift.{u} (alternatingGroup (Fin 5))
  let H := FreeGroup S
  let _ := resA5Kernel_normal.{u} H
  have hFinite : Finite (resA5Obj.{u} (_root_.GrpCat.of H)) := resA5Obj_finite_freeGroup.{u}
  have hNil : _root_.Group.IsNilpotent (resA5Obj.{u} (_root_.GrpCat.of H)) :=
    isNilpotent_of_finite_of_isTransfinitelyNilpotent
  let q : H →* alternatingGroup (Fin 5) := FreeGroup.lift ULift.down
  have hker : resA5Kernel.{u} H ≤ q.ker := fun x hx ↦ by
    have h1 : FreeGroup.lift (id : S → S) x = 1 :=
      MonoidHom.mem_ker.mp (_root_.Subgroup.mem_iInf.mp hx (FreeGroup.lift id))
    have hq : q x = (FreeGroup.lift (id : S → S) x).down := by
      have hcomp : q = MulEquiv.ulift.toMonoidHom.comp (FreeGroup.lift (id : S → S)) := by
        apply FreeGroup.ext_hom
        intro s
        rfl
      rw [hcomp, MonoidHom.comp_apply]
      rfl
    rw [MonoidHom.mem_ker, hq, h1]
    rfl
  let surjHom : (H ⧸ resA5Kernel.{u} H) →* alternatingGroup (Fin 5) :=
    QuotientGroup.lift (resA5Kernel.{u} H) q hker
  have hSurj : Function.Surjective surjHom := fun a ↦
    ⟨QuotientGroup.mk' (resA5Kernel.{u} H) (FreeGroup.of (ULift.up a)), by
      simp [surjHom, q]
      rfl⟩
  have hNilA5 : _root_.Group.IsNilpotent (alternatingGroup (Fin 5)) :=
    @_root_.Group.nilpotent_of_surjective _ _ _ _ hNil surjHom hSurj
  exact AlternatingGroup.not_isTransfinitelyNilpotent_finFive
    (@_root_.Group.isTransfinitelyNilpotent_of_isNilpotent _ _ hNilA5)

/-- **Counterexample to transfinite-nilpotency preservation by terminal unique reflections**: on
`GrpCat.{u}`, there exists a morphism property `W` admitting terminal unique reflections whose
epimorphic idempotent localization monad `terminalReflectionMonad W` sends the transfinitely
nilpotent group `FreeGroup (ULift A₅)` to a non-transfinitely-nilpotent group (in contrast to
`isNilpotent_monad_obj_of_forall_epi_eta`). -/
theorem exists_terminalReflectionMonad_not_isTransfinitelyNilpotent :
    ∃ (W : _root_.CategoryTheory.MorphismProperty _root_.GrpCat.{u})
      (_ : HasTerminalUniqueReflection W) (H : _root_.GrpCat.{u}),
      _root_.Group.IsTransfinitelyNilpotent H ∧
        (∀ G : _root_.GrpCat.{u}, Epi ((terminalReflectionMonad W).η.app G)) ∧
        ¬ _root_.Group.IsTransfinitelyNilpotent ((terminalReflectionMonad W).obj H) := by
  let _ : HasTerminalUniqueReflection (ofHoms resA5Eta.{u}) :=
    resA5_hasTerminalUniqueReflection.{u}
  refine ⟨ofHoms resA5Eta.{u}, ‹_›,
    _root_.GrpCat.of (FreeGroup (ULift.{u} (alternatingGroup (Fin 5)))),
    FreeGroup.instIsTransfinitelyNilpotent _, fun G ↦ ?_, fun htn ↦ ?_⟩
  · have hEq := comp_terminalReflectionMonadObjIso_inv (ofHoms resA5Eta.{u}) (resA5Eta.{u} G)
      (le_ullp_urlp _ _ ((ofHoms_iff resA5Eta.{u} (resA5Eta.{u} G)).mpr ⟨G, rfl⟩))
      (resA5Obj_toZero_mem_urlp.{u} G)
    have hEpi1 : Epi (resA5Eta.{u} G) :=
      (_root_.GrpCat.epi_iff_surjective _).mpr (surjective_resA5Eta.{u} G)
    rw [← hEq]
    exact epi_comp _ _
  · let H := _root_.GrpCat.of (FreeGroup (ULift.{u} (alternatingGroup (Fin 5))))
    have hIso : (terminalReflectionMonad (ofHoms resA5Eta.{u})).obj H ≅ resA5Obj.{u} H :=
      terminalReflectionMonadObjIso (ofHoms resA5Eta.{u}) (resA5Eta.{u} H)
        (le_ullp_urlp _ _ ((ofHoms_iff resA5Eta.{u} (resA5Eta.{u} H)).mpr ⟨H, rfl⟩))
        (resA5Obj_toZero_mem_urlp.{u} H)
    have htnRes : _root_.Group.IsTransfinitelyNilpotent (resA5Obj.{u} H) :=
      (_root_.Group.isTransfinitelyNilpotent_congr
        (_root_.CategoryTheory.Iso.groupIsoToMulEquiv hIso)).mp htn
    exact resA5Obj_not_isTransfinitelyNilpotent_freeGroup.{u} htnRes

/-- **Counterexample to transfinite-nilpotency preservation by epimorphic idempotent monads**:
there exists an epimorphic idempotent monad `L` on `GrpCat.{u}` and a transfinitely nilpotent
group `H` such that `L.obj H` is not transfinitely nilpotent. -/
theorem exists_idempotentMonad_epi_not_isTransfinitelyNilpotent :
    ∃ (L : _root_.CategoryTheory.Monad _root_.GrpCat.{u}) (_ : L.IsIdempotent)
      (H : _root_.GrpCat.{u}),
      _root_.Group.IsTransfinitelyNilpotent H ∧
        (∀ G : _root_.GrpCat.{u}, Epi (L.η.app G)) ∧
        ¬ _root_.Group.IsTransfinitelyNilpotent (L.obj H) := by
  obtain ⟨W, hW, H, htn, hepi, hnot⟩ :=
    exists_terminalReflectionMonad_not_isTransfinitelyNilpotent.{u}
  exact ⟨terminalReflectionMonad W, inferInstance, H, htn, hepi, hnot⟩

/-- Every group reflected by `{PaperLib.GrpCat.freeTwoAbelianizationHom}` is commutative. -/
instance instIsMulCommutativeFreeTwoReflectionObj (G : _root_.GrpCat.{u}) :
    IsMulCommutative
      ((terminalReflectionMonad (single GrpCat.freeTwoAbelianizationHom.{u})).obj G) := by
  refine (GrpCat.isFLocal_freeTwoAbelianizationHom_iff _).mp ?_
  rw [GrpCat.isFLocal_iff_mem_urlp_single]
  exact terminalReflectionMonad_toZero_mem_urlp (single GrpCat.freeTwoAbelianizationHom.{u}) G

/-- Every group reflected by `{PaperLib.GrpCat.freeTwoAbelianizationHom}` is nilpotent. -/
instance instIsNilpotentFreeTwoReflectionObj (G : _root_.GrpCat.{u}) :
    _root_.Group.IsNilpotent
      ((terminalReflectionMonad (single GrpCat.freeTwoAbelianizationHom.{u})).obj G) :=
  CommGroup.isNilpotent

/-- Every group reflected by `{PaperLib.GrpCat.freeTwoAbelianizationHom}` is transfinitely
nilpotent. -/
instance instIsTransfinitelyNilpotentFreeTwoReflectionObj (G : _root_.GrpCat.{u}) :
    _root_.Group.IsTransfinitelyNilpotent
      ((terminalReflectionMonad (single GrpCat.freeTwoAbelianizationHom.{u})).obj G) :=
  inferInstance

/-- The reflected object of `FreeGroup (ULift.{u} (Fin 2))` under the terminal reflection monad of
`{PaperLib.GrpCat.freeTwoAbelianizationHom}` is nontrivial. -/
instance instNontrivialFreeTwoReflectionObjFreeTwo :
    Nontrivial
      ((terminalReflectionMonad (single GrpCat.freeTwoAbelianizationHom.{u})).obj
        (_root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2))))) := by
  have hne :
      ((1 : ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ))) ≠
        (ULift.up (Multiplicative.ofAdd 1), 1) := by
    intro h
    have h1 := congrArg (fun p ↦ Multiplicative.toAdd p.1.down) h
    simp at h1
  refine ⟨⟨GrpCat.freeTwoReflectionObjFreeTwoIso.inv 1,
    GrpCat.freeTwoReflectionObjFreeTwoIso.inv (ULift.up (Multiplicative.ofAdd 1), 1),
    fun heq ↦ hne ?_⟩⟩
  have hhom := congrArg GrpCat.freeTwoReflectionObjFreeTwoIso.hom heq
  simpa using hhom

example :
    Nontrivial (FreeGroup (ULift.{u} (Fin 2))) ∧
      _root_.Group.IsTransfinitelyNilpotent (FreeGroup (ULift.{u} (Fin 2))) ∧
      ¬ _root_.Group.IsNilpotent (FreeGroup (ULift.{u} (Fin 2))) ∧
      Nontrivial
        ((terminalReflectionMonad (single GrpCat.freeTwoAbelianizationHom.{u})).obj
          (_root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2))))) ∧
      _root_.Group.IsNilpotent
        ((terminalReflectionMonad (single GrpCat.freeTwoAbelianizationHom.{u})).obj
          (_root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2))))) ∧
      _root_.Group.IsTransfinitelyNilpotent
        ((terminalReflectionMonad (single GrpCat.freeTwoAbelianizationHom.{u})).obj
          (_root_.GrpCat.of (FreeGroup (ULift.{u} (Fin 2))))) := by
  have hnsub : ¬ Subsingleton (ULift.{u} (Fin 2)) := fun h ↦ by
    have h01 : (ULift.up 0 : ULift.{u} (Fin 2)) = ULift.up 1 := Subsingleton.elim _ _
    exact absurd (congrArg Fin.val (ULift.up.inj h01)) (by decide)
  have hnt : Nontrivial (FreeGroup (ULift.{u} (Fin 2))) :=
    ⟨⟨FreeGroup.of (ULift.up 0), FreeGroup.of (ULift.up 1), fun h ↦ by
      have h01 := FreeGroup.of_injective h
      exact absurd (congrArg Fin.val (ULift.up.inj h01)) (by decide)⟩⟩
  refine ⟨hnt, inferInstance, ?_, inferInstance, inferInstance, inferInstance⟩
  rw [FreeGroup.isNilpotent_iff_subsingleton]
  exact hnsub

end Group

end PaperLib
