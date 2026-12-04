/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Condensed.Functors
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Filtered.Basic

import Mathlib.Condensed.Epi
import Mathlib.Condensed.Limits
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Topology.Category.CompHaus.Limits
import Mathlib.Topology.Category.Profinite.Limits
import Mathlib.Topology.Category.Stonean.Limits
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Quasicompact and Quasiseparated Condensed Sets and the Equivalence with `CompHaus`

This module develops the Clausen--Scholze theory of quasicompact (`qc`) and quasiseparated
(`qs`) condensed sets in an arbitrary universe `u`, using only standard Lean axioms.

## Main definitions

* `PaperLib.Condensed.QcqsSequentialPyknotic.IsQuasicompactCondensed`: A condensed set `X` is
  quasicompact if there exists a profinite set `S` and an epimorphism `S.toCondensed ⟶ X`.
* `PaperLib.Condensed.QcqsSequentialPyknotic.IsQuasiseparatedCondensed`: A condensed set `X` is
  quasiseparated if for all profinite sets `S, T` and morphisms `f : S.toCondensed ⟶ X`,
  `g : T.toCondensed ⟶ X`, the pullback `Limits.pullback f g` is quasicompact.
* `PaperLib.Condensed.QcqsSequentialPyknotic.QcqsCondensedSet`: The full subcategory of
  `CondensedSet.{u}` spanned by quasicompact quasiseparated (`qcqs`) condensed sets.
* `PaperLib.Condensed.QcqsSequentialPyknotic.QcqsSubobject`: The poset of `qcqs` subsheaves of a
  condensed set `X`, together with its diagram `qcqsSubobjectDiagram X` and canonical cocone
  `qcqsSubobjectCocone X`.

## Main results

* Characterizations of `IsQuasicompactCondensed` via `EffectiveEpi`, `Stonean`, and `CompHaus`,
  plus closure under isomorphisms, epimorphisms, finite coproducts, initial, and terminal
  condensed sets.
* Characterizations of `IsQuasiseparatedCondensed` via `Stonean`, `CompHaus`, and arbitrary
  quasicompact condensed sets, plus closure under isomorphisms and monomorphisms, and the fact
  that representable condensed sets `S.toCondensed` (`S : CompHaus.{u}`) are `qcqs`.
* Compact Hausdorffness and closedness of the quotient of a compact Hausdorff space by a closed
  equivalence relation (`compHausClosedQuotient_isClosedMap`,
  `compHausClosedQuotient_t2Space`, `compHausClosedQuotient_compactSpace`).
* `PaperLib.Condensed.QcqsSequentialPyknotic.qcqsCondensedSetEquivCompHaus`: The equivalence of
  categories `QcqsCondensedSet.{u} ≌ CompHaus.{u}`.
* `PaperLib.Condensed.QcqsSequentialPyknotic.quasiseparatedFilteredColimitCompactSubobjects`:
  Every quasiseparated condensed set `X` is the filtered colimit of its `qcqs` subobjects, whose
  transition maps correspond under `qcqsCondensedSetEquivCompHaus` to closed embeddings of
  compact Hausdorff spaces.

## References

* D. Clausen and P. Scholze, *Lectures on Condensed Mathematics*, Lecture 2 (2019).
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace PaperLib.Condensed.QcqsSequentialPyknotic

/-! ### Section 1: Internal Yoneda and Epimorphism Helpers -/

/-- Explicit identification of `U`-valued sections of `S.toCondensed` with morphisms `U ⟶ S`. -/
private def toCondensedSectionEquiv (S U : CompHaus.{u}) :
    S.toCondensed.obj.obj (op U) ≃ (U ⟶ S) where
  toFun g := g.down
  invFun f := ULift.up f
  left_inv _ := rfl
  right_inv _ := rfl

private lemma toCondensedSectionEquiv_map {S T U : CompHaus.{u}} (f : S ⟶ T)
    (g : S.toCondensed.obj.obj (op U)) :
    toCondensedSectionEquiv T U ((compHausToCondensed.map f).hom.app (op U) g) =
      toCondensedSectionEquiv S U g ≫ f :=
  rfl

private lemma toCondensedSectionEquiv_symm_map {S T U : CompHaus.{u}} (f : S ⟶ T) (g : U ⟶ S) :
    (compHausToCondensed.map f).hom.app (op U) ((toCondensedSectionEquiv S U).symm g) =
      (toCondensedSectionEquiv T U).symm (g ≫ f) :=
  rfl

/-- Explicit Yoneda correspondence between morphisms `S.toCondensed ⟶ X` and `S`-valued
sections `X.obj.obj (op S)`. -/
private def toCondensedHomEquiv (S : CompHaus.{u}) (X : CondensedSet.{u}) :
    (S.toCondensed ⟶ X) ≃ X.obj.obj (op S) where
  toFun f := f.hom.app (op S) ((toCondensedSectionEquiv S S).symm (𝟙 S))
  invFun x :=
    ⟨{
      app := fun U => TypeCat.ofHom fun g =>
        X.obj.map (toCondensedSectionEquiv S U.unop g).op x
      naturality := fun {U V} h => by
        ext g
        change (ConcreteCategory.hom (X.obj.map (h.unop ≫ toCondensedSectionEquiv S U.unop g).op))
          x = (ConcreteCategory.hom (X.obj.map h))
            ((ConcreteCategory.hom (X.obj.map (toCondensedSectionEquiv S U.unop g).op)) x)
        rw [op_comp, Functor.map_comp_apply]
        rfl
    }⟩
  left_inv f := by
    apply Condensed.hom_ext
    intro U
    ext g
    dsimp only
    change (ConcreteCategory.hom (X.obj.map (toCondensedSectionEquiv S U.unop g).op))
        ((ConcreteCategory.hom (f.hom.app (op S))) ((toCondensedSectionEquiv S S).symm (𝟙 S))) =
      (ConcreteCategory.hom (f.hom.app U)) g
    have hnat := ConcreteCategory.congr_hom (f.hom.naturality
      (toCondensedSectionEquiv S U.unop g).op) ((toCondensedSectionEquiv S S).symm (𝟙 S))
    simp only [comp_apply] at hnat
    rw [← hnat]
    congr 1
  right_inv x := by
    change (ConcreteCategory.hom (X.obj.map (𝟙 S).op)) x = x
    rw [op_id, Functor.map_id_apply]

private lemma toCondensedHomEquiv_apply {S : CompHaus.{u}} {X : CondensedSet.{u}}
    (f : S.toCondensed ⟶ X) :
    toCondensedHomEquiv S X f = f.hom.app (op S) ((toCondensedSectionEquiv S S).symm (𝟙 S)) :=
  rfl

private lemma toCondensedHomEquiv_symm_app {S U : CompHaus.{u}} {X : CondensedSet.{u}}
    (x : X.obj.obj (op S)) (g : U ⟶ S) :
    ((toCondensedHomEquiv S X).symm x).hom.app (op U) ((toCondensedSectionEquiv S U).symm g) =
      X.obj.map g.op x :=
  rfl

private lemma toCondensedHomEquiv_comp {S : CompHaus.{u}} {X Y : CondensedSet.{u}}
    (f : S.toCondensed ⟶ X) (g : X ⟶ Y) :
    toCondensedHomEquiv S Y (f ≫ g) = g.hom.app (op S) (toCondensedHomEquiv S X f) :=
  rfl

private lemma toCondensedHomEquiv_map_comp {S T : CompHaus.{u}} {X : CondensedSet.{u}}
    (a : S ⟶ T) (p : T.toCondensed ⟶ X) :
    toCondensedHomEquiv S X (compHausToCondensed.map a ≫ p) =
      p.hom.app (op S) ((toCondensedSectionEquiv T S).symm a) := by
  change p.hom.app (op S) ((toCondensedSectionEquiv T S).symm (𝟙 S ≫ a)) = _
  rw [Category.id_comp]

private lemma epi_compHausToCondensed_map_of_surjective {S T : CompHaus.{u}} (f : S ⟶ T)
    (hf : Function.Surjective f) : Epi (compHausToCondensed.map f) := by
  rw [CondensedSet.epi_iff_surjective_on_stonean]
  have hEpi : Epi f := ((CompHaus.effectiveEpi_tfae f).out 2 3).mpr hf
  intro U y
  let y' : U.compHaus ⟶ T := toCondensedSectionEquiv T U.compHaus y
  refine ⟨(toCondensedSectionEquiv S U.compHaus).symm (CompHaus.lift y' f), ?_⟩
  apply (toCondensedSectionEquiv T U.compHaus).injective
  rw [toCondensedSectionEquiv_map, Equiv.apply_symm_apply, CompHaus.lift_lifts]

private lemma epi_compHausToCondensed_map_of_epi {S T : CompHaus.{u}} (f : S ⟶ T) [Epi f] :
    Epi (compHausToCondensed.map f) :=
  epi_compHausToCondensed_map_of_surjective f (((CompHaus.effectiveEpi_tfae f).out 2 3).mp ‹_›)

private lemma epi_profiniteToCondensed_map_of_epi {S T : Profinite.{u}} (f : S ⟶ T) [Epi f] :
    Epi (profiniteToCondensed.map f) := by
  have hsurj : Function.Surjective f := ((Profinite.effectiveEpi_tfae f).out 2 3).mp ‹_›
  exact epi_compHausToCondensed_map_of_surjective (profiniteToCompHaus.map f) hsurj

private lemma epi_coprod_map {C : Type*} [Category* C] [HasBinaryCoproducts C]
    {A B X Y : C} (f : A ⟶ X) (g : B ⟶ Y) [Epi f] [Epi g] :
    Epi (coprod.map f g) := by
  constructor
  intro Z h₁ h₂ hh
  apply coprod.hom_ext
  · rw [← cancel_epi f]
    have h1 := coprod.inl ≫= hh
    simpa [coprod.inl_map_assoc] using h1
  · rw [← cancel_epi g]
    have h2 := coprod.inr ≫= hh
    simpa [coprod.inr_map_assoc] using h2

/-- Pullbacks in `CondensedSet` preserve epimorphisms in both legs simultaneously. -/
private lemma epi_pullback_map_of_epi {A B X Y Z : CondensedSet.{u}}
    (p : A ⟶ Y) (q : B ⟶ Z) [Epi p] [Epi q] (f : Y ⟶ X) (g : Z ⟶ X) :
    Epi (pullback.map (p ≫ f) (q ≫ g) f g p q (𝟙 X) (by simp) (by simp)) := by
  rw [CondensedSet.epi_iff_surjective_on_stonean]
  intro U z
  have hp : Function.Surjective (p.hom.app (op U.compHaus)) :=
    (CondensedSet.epi_iff_surjective_on_stonean p).mp ‹_› U
  have hq : Function.Surjective (q.hom.app (op U.compHaus)) :=
    (CondensedSet.epi_iff_surjective_on_stonean q).mp ‹_› U
  let y₁ : Y.obj.obj (op U.compHaus) := (pullback.fst f g).hom.app (op U.compHaus) z
  let z₁ : Z.obj.obj (op U.compHaus) := (pullback.snd f g).hom.app (op U.compHaus) z
  obtain ⟨a, ha⟩ := hp y₁
  obtain ⟨b, hb⟩ := hq z₁
  have hcond : f.hom.app (op U.compHaus) (p.hom.app (op U.compHaus) a) =
      g.hom.app (op U.compHaus) (q.hom.app (op U.compHaus) b) := by
    rw [ha, hb]
    have hpb := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (pullback.condition (f := f) (g := g)))
        (op U.compHaus)) z
    simpa [comp_apply] using hpb
  let fa : U.compHaus.toCondensed ⟶ A := (toCondensedHomEquiv U.compHaus A).symm a
  let fb : U.compHaus.toCondensed ⟶ B := (toCondensedHomEquiv U.compHaus B).symm b
  have hfa : toCondensedHomEquiv U.compHaus A fa = a := Equiv.apply_symm_apply _ a
  have hfb : toCondensedHomEquiv U.compHaus B fb = b := Equiv.apply_symm_apply _ b
  have hfab : fa ≫ (p ≫ f) = fb ≫ (q ≫ g) := by
    apply (toCondensedHomEquiv U.compHaus X).injective
    rw [← Category.assoc, toCondensedHomEquiv_comp, toCondensedHomEquiv_comp, hfa,
      ← Category.assoc, toCondensedHomEquiv_comp, toCondensedHomEquiv_comp, hfb]
    exact hcond
  let liftHom : U.compHaus.toCondensed ⟶ pullback (p ≫ f) (q ≫ g) := pullback.lift fa fb hfab
  let w : (pullback (p ≫ f) (q ≫ g)).obj.obj (op U.compHaus) :=
    toCondensedHomEquiv U.compHaus (pullback (p ≫ f) (q ≫ g)) liftHom
  refine ⟨w, ?_⟩
  let m := pullback.map (p ≫ f) (q ≫ g) f g p q (𝟙 X) (by simp) (by simp)
  have hhom : liftHom ≫ m = (toCondensedHomEquiv U.compHaus (pullback f g)).symm z := by
    apply pullback.hom_ext
    · apply (toCondensedHomEquiv U.compHaus Y).injective
      rw [Category.assoc, show m ≫ pullback.fst f g = pullback.fst (p ≫ f) (q ≫ g) ≫ p from
        pullback.lift_fst _ _ _, ← Category.assoc, pullback.lift_fst, toCondensedHomEquiv_comp, hfa,
        toCondensedHomEquiv_comp, Equiv.apply_symm_apply]
      exact ha
    · apply (toCondensedHomEquiv U.compHaus Z).injective
      rw [Category.assoc, show m ≫ pullback.snd f g = pullback.snd (p ≫ f) (q ≫ g) ≫ q from
        pullback.lift_snd _ _ _, ← Category.assoc, pullback.lift_snd, toCondensedHomEquiv_comp, hfb,
        toCondensedHomEquiv_comp, Equiv.apply_symm_apply]
      exact hb
  have hpt := congrArg (toCondensedHomEquiv U.compHaus (pullback f g)) hhom
  rw [toCondensedHomEquiv_comp, Equiv.apply_symm_apply] at hpt
  exact hpt

/-- If `m : X ⟶ Y` is a monomorphism, then the pullback of `f, g : A, B ⟶ X` is isomorphic
to the pullback of `f ≫ m, g ≫ m : A, B ⟶ Y`. -/
private noncomputable def pullbackIsoOfMono {C : Type*} [Category* C] [HasPullbacks C]
    {A B X Y : C} (f : A ⟶ X) (g : B ⟶ X) (m : X ⟶ Y) [Mono m] :
    pullback f g ≅ pullback (f ≫ m) (g ≫ m) where
  hom := pullback.lift (pullback.fst f g) (pullback.snd f g) (by
    rw [← Category.assoc, pullback.condition, Category.assoc])
  inv := pullback.lift (pullback.fst (f ≫ m) (g ≫ m)) (pullback.snd (f ≫ m) (g ≫ m)) (by
    rw [← cancel_mono m, Category.assoc, Category.assoc]
    exact pullback.condition)
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

/-- `compHausToCondensed` preserves limits of any shape `K`. -/
private instance instPreservesLimitsOfShapeCompHausToCondensed
    (K : Type*) [Category* K] :
    PreservesLimitsOfShape K compHausToCondensed.{u} := by
  change PreservesLimitsOfShape K ((coherentTopology CompHaus.{u}).uliftYoneda.{u + 1})
  infer_instance

/-! ### Section 2: Quasicompact Condensed Sets -/

/-- A condensed set `X` is quasicompact (`qc`) if it admits an epimorphism from `S.toCondensed`
for some profinite set `S : Profinite.{u}`. -/
def IsQuasicompactCondensed (X : CondensedSet.{u}) : Prop :=
  ∃ (S : Profinite.{u}) (p : S.toCondensed ⟶ X), Epi p

lemma isQuasicompactCondensed_def (X : CondensedSet.{u}) :
    IsQuasicompactCondensed X ↔ ∃ (S : Profinite.{u}) (p : S.toCondensed ⟶ X), Epi p :=
  Iff.rfl

/-- Every epimorphism in `CondensedSet` is an effective epimorphism, and vice versa. -/
theorem qcqs_epi_iff_effectiveEpi {X Y : CondensedSet.{u}} (f : X ⟶ Y) :
    Epi f ↔ EffectiveEpi f := by
  constructor
  · intro hf
    rw [← isRegularEpi_iff_effectiveEpi]
    exact IsRegularEpiCategory.regularEpiOfEpi f
  · intro hf
    exact inferInstance

/-- Quasicompactness is equivalent to admitting an effective epimorphism from a profinite set. -/
theorem isQuasicompactCondensed_iff_exists_effectiveEpi (X : CondensedSet.{u}) :
    IsQuasicompactCondensed X ↔ ∃ (S : Profinite.{u}) (p : S.toCondensed ⟶ X), EffectiveEpi p := by
  simp_rw [isQuasicompactCondensed_def, qcqs_epi_iff_effectiveEpi]

/-- Quasicompactness is equivalent to admitting an epimorphism from a Stonean space. -/
theorem isQuasicompactCondensed_iff_exists_stonean (X : CondensedSet.{u}) :
    IsQuasicompactCondensed X ↔ ∃ (S : Stonean.{u}) (p : S.toCondensed ⟶ X), Epi p := by
  constructor
  · rintro ⟨S, p, hp⟩
    let pS : S.presentation.toCondensed ⟶ S.toCondensed :=
      profiniteToCondensed.map (Profinite.presentation.π S)
    have hpS : Epi pS := epi_profiniteToCondensed_map_of_epi (Profinite.presentation.π S)
    refine ⟨S.presentation, pS ≫ p, ?_⟩
    exact ⟨fun g₁ g₂ hh => hp.left_cancellation _ _
      (hpS.left_cancellation _ _ (by simpa [Category.assoc] using hh))⟩
  · rintro ⟨S, p, hp⟩
    exact ⟨Stonean.toProfinite.obj S, p, hp⟩

/-- Quasicompactness is equivalent to admitting an epimorphism from a compact Hausdorff space. -/
theorem isQuasicompactCondensed_iff_exists_compHaus (X : CondensedSet.{u}) :
    IsQuasicompactCondensed X ↔ ∃ (S : CompHaus.{u}) (p : S.toCondensed ⟶ X), Epi p := by
  constructor
  · rintro ⟨S, p, hp⟩
    exact ⟨profiniteToCompHaus.obj S, p, hp⟩
  · rintro ⟨S, p, hp⟩
    rw [isQuasicompactCondensed_iff_exists_stonean]
    let pS : S.presentation.toCondensed ⟶ S.toCondensed :=
      compHausToCondensed.map (CompHaus.presentation.π S)
    have hpS : Epi pS := epi_compHausToCondensed_map_of_epi (CompHaus.presentation.π S)
    refine ⟨S.presentation, pS ≫ p, ?_⟩
    exact ⟨fun g₁ g₂ hh => hp.left_cancellation _ _
      (hpS.left_cancellation _ _ (by simpa [Category.assoc] using hh))⟩

/-- Quasicompactness is closed under quotients (epimorphisms). -/
theorem isQuasicompactCondensed_of_epi {X Y : CondensedSet.{u}} (f : X ⟶ Y) [Epi f]
    (hX : IsQuasicompactCondensed X) : IsQuasicompactCondensed Y := by
  rcases hX with ⟨S, p, hp⟩
  exact ⟨S, p ≫ f, epi_comp p f⟩

/-- Quasicompactness is invariant under isomorphism. -/
theorem isQuasicompactCondensed_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y)
    (hX : IsQuasicompactCondensed X) : IsQuasicompactCondensed Y :=
  isQuasicompactCondensed_of_epi e.hom hX

/-- Isomorphic condensed sets have the same quasicompactness property. -/
theorem isQuasicompactCondensed_iff_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y) :
    IsQuasicompactCondensed X ↔ IsQuasicompactCondensed Y :=
  ⟨isQuasicompactCondensed_of_iso e, isQuasicompactCondensed_of_iso e.symm⟩

/-- Every compact Hausdorff space defines a quasicompact condensed set. -/
@[simp]
theorem isQuasicompactCondensed_compHaus (S : CompHaus.{u}) :
    IsQuasicompactCondensed S.toCondensed :=
  (isQuasicompactCondensed_iff_exists_compHaus _).mpr ⟨S, 𝟙 S.toCondensed, inferInstance⟩

/-- Every profinite space defines a quasicompact condensed set. -/
@[simp]
theorem isQuasicompactCondensed_profinite (S : Profinite.{u}) :
    IsQuasicompactCondensed S.toCondensed :=
  ⟨S, 𝟙 S.toCondensed, inferInstance⟩

/-- Every Stonean space defines a quasicompact condensed set. -/
@[simp]
theorem isQuasicompactCondensed_stonean (S : Stonean.{u}) :
    IsQuasicompactCondensed S.toCondensed :=
  (isQuasicompactCondensed_iff_exists_stonean _).mpr ⟨S, 𝟙 S.toCondensed, inferInstance⟩

/-- Quasicompact condensed sets are closed under binary coproducts. -/
theorem isQuasicompactCondensed_coprod {X Y : CondensedSet.{u}}
    (hX : IsQuasicompactCondensed X) (hY : IsQuasicompactCondensed Y) :
    IsQuasicompactCondensed (X ⨿ Y) := by
  rw [isQuasicompactCondensed_iff_exists_compHaus] at hX hY ⊢
  rcases hX with ⟨S, p, hp⟩
  rcases hY with ⟨T, q, hq⟩
  refine ⟨S ⨿ T, (PreservesColimitPair.iso compHausToCondensed S T).inv ≫ coprod.map p q, ?_⟩
  have hmap : Epi (coprod.map p q) := @epi_coprod_map _ _ _ _ _ _ _ p q hp hq
  have hIsoEpi : Epi (PreservesColimitPair.iso compHausToCondensed S T).inv := inferInstance
  exact ⟨fun g₁ g₂ hh => hmap.left_cancellation _ _
    (hIsoEpi.left_cancellation _ _ (by simpa [Category.assoc] using hh))⟩

/-- Any initial condensed set is quasicompact. -/
theorem isQuasicompactCondensed_of_isInitial {X : CondensedSet.{u}} (hX : IsInitial X) :
    IsQuasicompactCondensed X := by
  have hInitComp : IsInitial (CompHaus.of PEmpty.{u + 1}) :=
    IsInitial.ofUniqueHom
      (fun Y => CompHausLike.ofHom _ ⟨PEmpty.elim, continuous_of_discreteTopology⟩)
      (fun Y m => by ext x; exact x.elim)
  have hInitCond : IsInitial (CompHaus.of PEmpty.{u + 1}).toCondensed :=
    hInitComp.isInitialObj compHausToCondensed _
  exact isQuasicompactCondensed_of_iso (hInitCond.uniqueUpToIso hX)
    (isQuasicompactCondensed_compHaus _)

/-- The chosen initial condensed set `⊥_ CondensedSet.{u}` is quasicompact. -/
@[simp]
theorem isQuasicompactCondensed_initial :
    IsQuasicompactCondensed (⊥_ CondensedSet.{u}) :=
  isQuasicompactCondensed_of_isInitial initialIsInitial

/-- Any terminal condensed set is quasicompact. -/
theorem isQuasicompactCondensed_of_isTerminal {X : CondensedSet.{u}} (hX : IsTerminal X) :
    IsQuasicompactCondensed X := by
  have hTermCond : IsTerminal (CompHaus.of PUnit.{u + 1}).toCondensed :=
    CompHaus.isTerminalPUnit.{u}.isTerminalObj compHausToCondensed _
  exact isQuasicompactCondensed_of_iso (hTermCond.uniqueUpToIso hX)
    (isQuasicompactCondensed_compHaus _)

/-- The chosen terminal condensed set `⊤_ CondensedSet.{u}` is quasicompact. -/
@[simp]
theorem isQuasicompactCondensed_terminal :
    IsQuasicompactCondensed (⊤_ CondensedSet.{u}) :=
  isQuasicompactCondensed_of_isTerminal terminalIsTerminal

/-! ### Section 3: Quasiseparated Condensed Sets -/

/-- A condensed set `X` is quasiseparated (`qs`) if for all profinite sets `S, T` and morphisms
`f : S.toCondensed ⟶ X`, `g : T.toCondensed ⟶ X`, the fiber product `Limits.pullback f g` is
quasicompact. -/
def IsQuasiseparatedCondensed (X : CondensedSet.{u}) : Prop :=
  ∀ ⦃S T : Profinite.{u}⦄ (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X),
    IsQuasicompactCondensed (pullback f g)

lemma isQuasiseparatedCondensed_def (X : CondensedSet.{u}) :
    IsQuasiseparatedCondensed X ↔
      ∀ ⦃S T : Profinite.{u}⦄ (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X),
        IsQuasicompactCondensed (pullback f g) :=
  Iff.rfl

/-- Quasiseparatedness is equivalent to checking fiber products of morphisms from Stonean
spaces. -/
theorem isQuasiseparatedCondensed_iff_stonean (X : CondensedSet.{u}) :
    IsQuasiseparatedCondensed X ↔
      ∀ ⦃S T : Stonean.{u}⦄ (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X),
        IsQuasicompactCondensed (pullback f g) := by
  constructor
  · intro hX S T f g
    exact hX (S := Stonean.toProfinite.obj S) (T := Stonean.toProfinite.obj T) f g
  · intro hX S T f g
    let pS := profiniteToCondensed.map (Profinite.presentation.π S)
    let pT := profiniteToCondensed.map (Profinite.presentation.π T)
    have hpS : Epi pS := epi_profiniteToCondensed_map_of_epi (Profinite.presentation.π S)
    have hpT : Epi pT := epi_profiniteToCondensed_map_of_epi (Profinite.presentation.π T)
    have hpb : IsQuasicompactCondensed (pullback (pS ≫ f) (pT ≫ g)) :=
      hX (pS ≫ f) (pT ≫ g)
    let m := pullback.map (pS ≫ f) (pT ≫ g) f g pS pT (𝟙 X) (by simp) (by simp)
    have hm : Epi m := @epi_pullback_map_of_epi _ _ _ _ _ pS pT hpS hpT f g
    exact @isQuasicompactCondensed_of_epi _ _ m hm hpb

/-- Quasiseparatedness is equivalent to checking fiber products of morphisms from arbitrary
quasicompact condensed sets. -/
theorem isQuasiseparatedCondensed_iff_qc (X : CondensedSet.{u}) :
    IsQuasiseparatedCondensed X ↔
      ∀ ⦃Y Z : CondensedSet.{u}⦄ (_ : IsQuasicompactCondensed Y) (_ : IsQuasicompactCondensed Z)
        (f : Y ⟶ X) (g : Z ⟶ X), IsQuasicompactCondensed (pullback f g) := by
  constructor
  · intro hX Y Z hY hZ f g
    rcases hY with ⟨S, p, hp⟩
    rcases hZ with ⟨T, q, hq⟩
    have hpb : IsQuasicompactCondensed (pullback (p ≫ f) (q ≫ g)) := hX (p ≫ f) (q ≫ g)
    let m := pullback.map (p ≫ f) (q ≫ g) f g p q (𝟙 X) (by simp) (by simp)
    have hm : Epi m := @epi_pullback_map_of_epi _ _ _ _ _ p q hp hq f g
    exact @isQuasicompactCondensed_of_epi _ _ m hm hpb
  · intro hX S T f g
    exact hX (isQuasicompactCondensed_profinite S) (isQuasicompactCondensed_profinite T) f g

/-- Quasiseparatedness is equivalent to checking fiber products of morphisms from compact
Hausdorff spaces. -/
theorem isQuasiseparatedCondensed_iff_compHaus (X : CondensedSet.{u}) :
    IsQuasiseparatedCondensed X ↔
      ∀ ⦃S T : CompHaus.{u}⦄ (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X),
        IsQuasicompactCondensed (pullback f g) := by
  constructor
  · intro hX S T f g
    exact (isQuasiseparatedCondensed_iff_qc X).mp hX
      (isQuasicompactCondensed_compHaus S) (isQuasicompactCondensed_compHaus T) f g
  · intro hX S T f g
    exact hX (S := profiniteToCompHaus.obj S) (T := profiniteToCompHaus.obj T) f g

/-- Quasiseparatedness is inherited by subobjects (monomorphisms). -/
theorem isQuasiseparatedCondensed_of_mono {X Y : CondensedSet.{u}} (m : X ⟶ Y) [Mono m]
    (hY : IsQuasiseparatedCondensed Y) : IsQuasiseparatedCondensed X := by
  intro S T f g
  exact isQuasicompactCondensed_of_iso (pullbackIsoOfMono f g m).symm (hY (f ≫ m) (g ≫ m))

/-- Quasiseparatedness is invariant under isomorphism. -/
theorem isQuasiseparatedCondensed_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y)
    (hX : IsQuasiseparatedCondensed X) : IsQuasiseparatedCondensed Y :=
  isQuasiseparatedCondensed_of_mono e.inv hX

/-- Isomorphic condensed sets have the same quasiseparatedness property. -/
theorem isQuasiseparatedCondensed_iff_of_iso {X Y : CondensedSet.{u}} (e : X ≅ Y) :
    IsQuasiseparatedCondensed X ↔ IsQuasiseparatedCondensed Y :=
  ⟨isQuasiseparatedCondensed_of_iso e, isQuasiseparatedCondensed_of_iso e.symm⟩

/-- Every compact Hausdorff space defines a quasiseparated condensed set. -/
@[simp]
theorem isQuasiseparatedCondensed_compHaus (S : CompHaus.{u}) :
    IsQuasiseparatedCondensed S.toCondensed := by
  intro A B f g
  let f' : profiniteToCompHaus.obj A ⟶ S := compHausToCondensed.preimage f
  let g' : profiniteToCompHaus.obj B ⟶ S := compHausToCondensed.preimage g
  have hf : compHausToCondensed.map f' = f := compHausToCondensed.map_preimage f
  have hg : compHausToCondensed.map g' = g := compHausToCondensed.map_preimage g
  rw [← hf, ← hg]
  exact isQuasicompactCondensed_of_iso (PreservesPullback.iso compHausToCondensed f' g')
    (isQuasicompactCondensed_compHaus (pullback f' g'))

/-- Every profinite space defines a quasiseparated condensed set. -/
@[simp]
theorem isQuasiseparatedCondensed_profinite (S : Profinite.{u}) :
    IsQuasiseparatedCondensed S.toCondensed :=
  isQuasiseparatedCondensed_compHaus (profiniteToCompHaus.obj S)

/-- Every Stonean space defines a quasiseparated condensed set. -/
@[simp]
theorem isQuasiseparatedCondensed_stonean (S : Stonean.{u}) :
    IsQuasiseparatedCondensed S.toCondensed :=
  isQuasiseparatedCondensed_compHaus S.compHaus

/-- A condensed set `X` is `n`-quasicompact in the Clausen--Scholze hierarchy if `X` is
quasicompact (`n = 0`), or (`n = m + 1`) `X` is quasicompact and every pullback
`S.toCondensed ×_X T.toCondensed` over profinite sets `S, T` is `m`-quasicompact. -/
def IsNQuasicompactCondensed : ℕ → CondensedSet.{u} → Prop
  | 0, X => IsQuasicompactCondensed X
  | n + 1, X =>
    IsQuasicompactCondensed X ∧
      ∀ ⦃S T : Profinite.{u}⦄ (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X),
        IsNQuasicompactCondensed n (pullback f g)

@[simp]
theorem isNQuasicompactCondensed_zero (X : CondensedSet.{u}) :
    IsNQuasicompactCondensed 0 X ↔ IsQuasicompactCondensed X :=
  Iff.rfl

@[simp]
theorem isNQuasicompactCondensed_one (X : CondensedSet.{u}) :
    IsNQuasicompactCondensed 1 X ↔
      IsQuasicompactCondensed X ∧ IsQuasiseparatedCondensed X :=
  Iff.rfl

/-- Every `n`-quasicompact condensed set is quasicompact. -/
theorem isNQuasicompactCondensed_quasicompact :
    ∀ {n : ℕ} {X : CondensedSet.{u}},
      IsNQuasicompactCondensed n X → IsQuasicompactCondensed X
  | 0, _, h => h
  | _ + 1, _, h => h.1

/-- `n`-quasicompactness is invariant under isomorphism. -/
theorem isNQuasicompactCondensed_of_iso {n : ℕ} {X Y : CondensedSet.{u}} (e : X ≅ Y)
    (hX : IsNQuasicompactCondensed n X) : IsNQuasicompactCondensed n Y := by
  induction n generalizing X Y with
  | zero => exact isQuasicompactCondensed_of_iso e hX
  | succ _ ih =>
    exact ⟨isQuasicompactCondensed_of_iso e hX.1, fun _ _ f g =>
      ih (pullbackIsoOfMono f g e.inv).symm (hX.2 (f ≫ e.inv) (g ≫ e.inv))⟩

/-- Every compact Hausdorff space defines an `n`-quasicompact condensed set for all `n`. -/
@[simp]
theorem isNQuasicompactCondensed_compHaus :
    ∀ (n : ℕ) (S : CompHaus.{u}), IsNQuasicompactCondensed n S.toCondensed
  | 0, S => isQuasicompactCondensed_compHaus S
  | n + 1, S => by
    refine ⟨isQuasicompactCondensed_compHaus S, fun A B f g => ?_⟩
    let f' : profiniteToCompHaus.obj A ⟶ S := compHausToCondensed.preimage f
    let g' : profiniteToCompHaus.obj B ⟶ S := compHausToCondensed.preimage g
    have hf : compHausToCondensed.map f' = f := compHausToCondensed.map_preimage f
    have hg : compHausToCondensed.map g' = g := compHausToCondensed.map_preimage g
    rw [← hf, ← hg]
    exact isNQuasicompactCondensed_of_iso (PreservesPullback.iso compHausToCondensed f' g')
      (isNQuasicompactCondensed_compHaus n (pullback f' g'))

/-! ### Section 4: Closed Equivalence Relation Quotients in `CompHaus` -/

/-- The quotient map of a compact Hausdorff space by a closed equivalence relation is a closed
map. -/
theorem compHausClosedQuotient_isClosedMap {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (s : Setoid S) (hs : IsClosed {p : S × S | s.r p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := by
  intro K hK
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  have hpre : Quotient.mk' (s := s) ⁻¹' (Quotient.mk s '' K) =
      Prod.fst '' ({p : S × S | s.r p.1 p.2} ∩ (Set.univ ×ˢ K)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨x, y, ⟨Setoid.symm (Quotient.exact hyx), hy⟩, rfl⟩
    · rintro ⟨a, b, ⟨hab, hb⟩, rfl⟩
      exact ⟨b, hb, Quotient.sound (Setoid.symm hab)⟩
  rw [hpre]
  have hclosed : IsClosed ({p : S × S | s.r p.1 p.2} ∩ (Set.univ ×ˢ K)) :=
    hs.inter (isClosed_univ.prod hK)
  exact (hclosed.isCompact.image continuous_fst).isClosed

/-- The quotient of a compact space by any equivalence relation is compact. -/
theorem compHausClosedQuotient_compactSpace {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (s : Setoid S) : CompactSpace (Quotient s) :=
  Quotient.compactSpace

/-- The quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff. -/
theorem compHausClosedQuotient_t2Space {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (s : Setoid S) (hs : IsClosed {p : S × S | s.r p.1 p.2}) :
    T2Space (Quotient s) := by
  have hclosedMap : IsClosedMap (Quotient.mk s) := compHausClosedQuotient_isClosedMap s hs
  rw [t2Space_iff_disjoint_nhds]
  intro q₁ q₂ hne
  induction q₁ using Quotient.inductionOn with | h x₁ =>
  induction q₂ using Quotient.inductionOn with | h x₂ =>
  let F₁ : Set S := Quotient.mk s ⁻¹' {⟦x₁⟧}
  let F₂ : Set S := Quotient.mk s ⁻¹' {⟦x₂⟧}
  have hF₁ : IsClosed F₁ := by
    have hEq : F₁ = (fun y : S => (y, x₁)) ⁻¹' {p : S × S | s.r p.1 p.2} := by
      ext y
      simp [F₁, Quotient.eq]
    rw [hEq]
    exact hs.preimage (continuous_id.prodMk continuous_const)
  have hF₂ : IsClosed F₂ := by
    have hEq : F₂ = (fun y : S => (y, x₂)) ⁻¹' {p : S × S | s.r p.1 p.2} := by
      ext y
      simp [F₂, Quotient.eq]
    rw [hEq]
    exact hs.preimage (continuous_id.prodMk continuous_const)
  have hdisjF : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((Set.mem_singleton_iff.mp hy₁).symm.trans (Set.mem_singleton_iff.mp hy₂))
  obtain ⟨U₁, U₂, hU₁, hU₂, hF₁U₁, hF₂U₂, hdisjU⟩ := normal_separation hF₁ hF₂ hdisjF
  let V₁ : Set (Quotient s) := (Quotient.mk s '' U₁ᶜ)ᶜ
  let V₂ : Set (Quotient s) := (Quotient.mk s '' U₂ᶜ)ᶜ
  have hV₁ : IsOpen V₁ := (hclosedMap U₁ᶜ hU₁.isClosed_compl).isOpen_compl
  have hV₂ : IsOpen V₂ := (hclosedMap U₂ᶜ hU₂.isClosed_compl).isOpen_compl
  have hx₁V₁ : ⟦x₁⟧ ∈ V₁ := by
    rintro ⟨y, hy, hyx⟩
    exact hy (hF₁U₁ (Set.mem_singleton_iff.mpr hyx))
  have hx₂V₂ : ⟦x₂⟧ ∈ V₂ := by
    rintro ⟨y, hy, hyx⟩
    exact hy (hF₂U₂ (Set.mem_singleton_iff.mpr hyx))
  have hdisjV : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    intro q hq₁ hq₂
    induction q using Quotient.inductionOn with | h z =>
    have hz₁ : z ∈ U₁ := by
      by_contra hz
      exact hq₁ ⟨z, hz, rfl⟩
    have hz₂ : z ∈ U₂ := by
      by_contra hz
      exact hq₂ ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp hdisjU hz₁ hz₂
  exact Filter.disjoint_of_disjoint_of_mem hdisjV (hV₁.mem_nhds hx₁V₁) (hV₂.mem_nhds hx₂V₂)

/-- The compact Hausdorff space formed by quotienting `S : CompHaus.{u}` by a closed
equivalence relation `s`. -/
@[expose] def compHausClosedQuotient (S : CompHaus.{u}) (s : Setoid S)
    (hs : IsClosed {p : S × S | s.r p.1 p.2}) : CompHaus.{u} :=
  @CompHaus.of (Quotient s) inferInstance
    (compHausClosedQuotient_compactSpace s)
    (compHausClosedQuotient_t2Space s hs)

/-- The quotient projection `S ⟶ compHausClosedQuotient S s hs` in `CompHaus.{u}`. -/
@[expose] def compHausClosedQuotientMk (S : CompHaus.{u}) (s : Setoid S)
    (hs : IsClosed {p : S × S | s.r p.1 p.2}) :
    S ⟶ compHausClosedQuotient S s hs :=
  ConcreteCategory.ofHom ⟨Quotient.mk s, continuous_quotient_mk'⟩

lemma compHausClosedQuotientMk_apply (S : CompHaus.{u}) (s : Setoid S)
    (hs : IsClosed {p : S × S | s.r p.1 p.2}) (x : S) :
    compHausClosedQuotientMk S s hs x = Quotient.mk s x :=
  rfl

lemma compHausClosedQuotientMk_surjective (S : CompHaus.{u}) (s : Setoid S)
    (hs : IsClosed {p : S × S | s.r p.1 p.2}) :
    Function.Surjective (compHausClosedQuotientMk S s hs) :=
  Quotient.mk_surjective

/-! ### Section 5: Equivalence Between `QcqsCondensedSet` and `CompHaus` -/

/-- The object property selecting quasicompact quasiseparated (`qcqs`) condensed sets. -/
abbrev qcqsObjectProperty : ObjectProperty CondensedSet.{u} :=
  fun X : CondensedSet.{u} => IsQuasicompactCondensed X ∧ IsQuasiseparatedCondensed X

/-- The full subcategory of `CondensedSet.{u}` spanned by quasicompact quasiseparated (`qcqs`)
condensed sets. -/
abbrev QcqsCondensedSet : Type (u + 2) :=
  qcqsObjectProperty.{u}.FullSubcategory

/-- The canonical embedding `CompHaus.{u} ⥤ QcqsCondensedSet.{u}` sending `S` to
`S.toCondensed`. -/
@[expose] def compHausToQcqs : CompHaus.{u} ⥤ QcqsCondensedSet.{u} :=
  ObjectProperty.lift qcqsObjectProperty.{u} compHausToCondensed fun S =>
    ⟨isQuasicompactCondensed_compHaus S, isQuasiseparatedCondensed_compHaus S⟩

@[simp]
lemma compHausToQcqs_obj_obj (S : CompHaus.{u}) :
    (compHausToQcqs.obj S).obj = S.toCondensed :=
  rfl

@[simp]
lemma compHausToQcqs_map_hom {S T : CompHaus.{u}} (f : S ⟶ T) :
    (compHausToQcqs.map f).hom = compHausToCondensed.map f :=
  rfl

/-- `compHausToQcqs` is full. -/
lemma qcqs_compHausToQcqs_full : compHausToQcqs.{u}.Full :=
  Functor.Full.of_comp_faithful_iso
    (F := compHausToQcqs) (G := ObjectProperty.ι qcqsObjectProperty.{u})
    (Iso.refl compHausToCondensed)

/-- `compHausToQcqs` is faithful. -/
lemma qcqs_compHausToQcqs_faithful : compHausToQcqs.{u}.Faithful :=
  Functor.Faithful.of_comp_iso
    (F := compHausToQcqs) (G := ObjectProperty.ι qcqsObjectProperty.{u})
    (Iso.refl compHausToCondensed)

/-- Key lifting step for essential surjectivity: every `qcqs` condensed set is isomorphic to
`Q.toCondensed` for a compact Hausdorff quotient `Q`. -/
private lemma exists_compHaus_iso_of_qcqs (X : CondensedSet.{u})
    (hqc : IsQuasicompactCondensed X) (hqs : IsQuasiseparatedCondensed X) :
    ∃ Q : CompHaus.{u}, Nonempty (Q.toCondensed ≅ X) := by
  classical
  rcases hqc with ⟨S, p, hp⟩
  have hpb : IsQuasicompactCondensed (pullback p p) := hqs p p
  rcases hpb with ⟨T, q, hq⟩
  let S' : CompHaus.{u} := profiniteToCompHaus.obj S
  let T' : CompHaus.{u} := profiniteToCompHaus.obj T
  let p' : S'.toCondensed ⟶ X := p
  let q' : T'.toCondensed ⟶ pullback p' p' := q
  have hp' : Epi p' := hp
  have hq' : Epi q' := hq
  let r₁ : T' ⟶ S' := compHausToCondensed.preimage (q' ≫ pullback.fst p' p')
  let r₂ : T' ⟶ S' := compHausToCondensed.preimage (q' ≫ pullback.snd p' p')
  have hr₁ : compHausToCondensed.map r₁ = q' ≫ pullback.fst p' p' :=
    compHausToCondensed.map_preimage _
  have hr₂ : compHausToCondensed.map r₂ = q' ≫ pullback.snd p' p' :=
    compHausToCondensed.map_preimage _
  -- Kernel characterization on any Stonean test object `U`.
  have hker : ∀ (U : Stonean.{u}) (a b : U.compHaus ⟶ S'),
      p'.hom.app (op U.compHaus) ((toCondensedSectionEquiv S' U.compHaus).symm a) =
        p'.hom.app (op U.compHaus) ((toCondensedSectionEquiv S' U.compHaus).symm b) ↔
      ∃ c : U.compHaus ⟶ T', c ≫ r₁ = a ∧ c ≫ r₂ = b := by
    intro U a b
    constructor
    · intro hab
      have hcomm : compHausToCondensed.map a ≫ p' = compHausToCondensed.map b ≫ p' := by
        apply (toCondensedHomEquiv U.compHaus X).injective
        rw [toCondensedHomEquiv_map_comp, toCondensedHomEquiv_map_comp]
        exact hab
      let liftPB : U.compHaus.toCondensed ⟶ pullback p' p' :=
        pullback.lift (compHausToCondensed.map a) (compHausToCondensed.map b) hcomm
      have hqU := (CondensedSet.epi_iff_surjective_on_stonean q').mp hq' U
      obtain ⟨cRaw, hc⟩ := hqU (toCondensedHomEquiv U.compHaus (pullback p' p') liftPB)
      let c : U.compHaus ⟶ T' := toCondensedSectionEquiv T' U.compHaus cRaw
      have hc' : q'.hom.app (op U.compHaus) ((toCondensedSectionEquiv T' U.compHaus).symm c) =
          toCondensedHomEquiv U.compHaus (pullback p' p') liftPB := by
        dsimp [c]
        rw [Equiv.symm_apply_apply]
        exact hc
      refine ⟨c, ?_, ?_⟩
      · have h1 := congrArg ((pullback.fst p' p').hom.app (op U.compHaus)) hc'
        have h1L : (pullback.fst p' p').hom.app (op U.compHaus)
            (q'.hom.app (op U.compHaus) ((toCondensedSectionEquiv T' U.compHaus).symm c)) =
            (toCondensedSectionEquiv S' U.compHaus).symm (c ≫ r₁) := by
          change (q' ≫ pullback.fst p' p').hom.app (op U.compHaus)
            ((toCondensedSectionEquiv T' U.compHaus).symm c) = _
          rw [← hr₁, toCondensedSectionEquiv_symm_map]
        have h1R : (pullback.fst p' p').hom.app (op U.compHaus)
            (toCondensedHomEquiv U.compHaus (pullback p' p') liftPB) =
            (toCondensedSectionEquiv S' U.compHaus).symm a := by
          rw [← toCondensedHomEquiv_comp, pullback.lift_fst]
          change (compHausToCondensed.map a).hom.app (op U.compHaus)
            ((toCondensedSectionEquiv U.compHaus U.compHaus).symm (𝟙 U.compHaus)) = _
          rw [toCondensedSectionEquiv_symm_map, Category.id_comp]
        rw [h1L, h1R] at h1
        exact (toCondensedSectionEquiv S' U.compHaus).symm.injective h1
      · have h2 := congrArg ((pullback.snd p' p').hom.app (op U.compHaus)) hc'
        have h2L : (pullback.snd p' p').hom.app (op U.compHaus)
            (q'.hom.app (op U.compHaus) ((toCondensedSectionEquiv T' U.compHaus).symm c)) =
            (toCondensedSectionEquiv S' U.compHaus).symm (c ≫ r₂) := by
          change (q' ≫ pullback.snd p' p').hom.app (op U.compHaus)
            ((toCondensedSectionEquiv T' U.compHaus).symm c) = _
          rw [← hr₂, toCondensedSectionEquiv_symm_map]
        have h2R : (pullback.snd p' p').hom.app (op U.compHaus)
            (toCondensedHomEquiv U.compHaus (pullback p' p') liftPB) =
            (toCondensedSectionEquiv S' U.compHaus).symm b := by
          rw [← toCondensedHomEquiv_comp, pullback.lift_snd]
          change (compHausToCondensed.map b).hom.app (op U.compHaus)
            ((toCondensedSectionEquiv U.compHaus U.compHaus).symm (𝟙 U.compHaus)) = _
          rw [toCondensedSectionEquiv_symm_map, Category.id_comp]
        rw [h2L, h2R] at h2
        exact (toCondensedSectionEquiv S' U.compHaus).symm.injective h2
    · rintro ⟨c, rfl, rfl⟩
      have hcond : compHausToCondensed.map r₁ ≫ p' = compHausToCondensed.map r₂ ≫ p' := by
        rw [hr₁, hr₂, Category.assoc, Category.assoc, pullback.condition]
      have hpt := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hcond) (op U.compHaus))
        ((toCondensedSectionEquiv T' U.compHaus).symm c)
      simpa [comp_apply, toCondensedSectionEquiv_symm_map] using hpt
  -- Evaluate at a single point `pt : Stonean` to show `R` is an equivalence relation.
  let pt : Stonean.{u} := Stonean.mkFinite PUnit.{u + 1}
  let constS : S' → (pt.compHaus ⟶ S') :=
    fun x => CompHausLike.ofHom _ ⟨fun _ => x, continuous_const⟩
  let evalPt : S' → X.obj.obj (op pt.compHaus) :=
    fun x => p'.hom.app (op pt.compHaus) ((toCondensedSectionEquiv S' pt.compHaus).symm (constS x))
  let R : S' → S' → Prop :=
    fun x y => ∃ t : T', r₁ t = x ∧ r₂ t = y
  have hR_iff : ∀ x y, R x y ↔ evalPt x = evalPt y := by
    intro x y
    rw [show evalPt x = evalPt y ↔
        ∃ c : pt.compHaus ⟶ T', c ≫ r₁ = constS x ∧ c ≫ r₂ = constS y from
        hker pt (constS x) (constS y)]
    constructor
    · rintro ⟨t, h1, h2⟩
      refine ⟨CompHausLike.ofHom _ ⟨fun _ => t, continuous_const⟩, ?_, ?_⟩
      · ext _; exact h1
      · ext _; exact h2
    · rintro ⟨c, h1, h2⟩
      refine ⟨c PUnit.unit, ?_, ?_⟩
      · exact ConcreteCategory.congr_hom h1 PUnit.unit
      · exact ConcreteCategory.congr_hom h2 PUnit.unit
  let s : Setoid S' :=
    { r := R
      iseqv :=
        { refl := fun x => (hR_iff x x).mpr rfl
          symm := fun h => (hR_iff _ _).mpr ((hR_iff _ _).mp h).symm
          trans := fun h1 h2 =>
            (hR_iff _ _).mpr (((hR_iff _ _).mp h1).trans ((hR_iff _ _).mp h2)) } }
  have hsClosed : IsClosed {z : S' × S' | s.r z.1 z.2} := by
    have hrange : {z : S' × S' | s.r z.1 z.2} = Set.range (fun t : T' => (r₁ t, r₂ t)) := by
      ext ⟨x, y⟩
      exact ⟨fun ⟨t, ht1, ht2⟩ => ⟨t, Prod.ext ht1 ht2⟩,
        fun ⟨t, ht⟩ => ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩⟩
    rw [hrange, ← Set.image_univ]
    exact (isCompact_univ.image (r₁.hom.hom.continuous.prodMk r₂.hom.hom.continuous)).isClosed
  let Q : CompHaus.{u} := compHausClosedQuotient S' s hsClosed
  let π : S' ⟶ Q := compHausClosedQuotientMk S' s hsClosed
  have hπEpi : Epi (compHausToCondensed.map π) :=
    epi_compHausToCondensed_map_of_surjective π (compHausClosedQuotientMk_surjective S' s hsClosed)
  -- Compare kernels of `p'` and `compHausToCondensed.map π` on every Stonean `U`.
  have hkerEq : ∀ (U : Stonean.{u}) (a b : U.compHaus ⟶ S'),
      p'.hom.app (op U.compHaus) ((toCondensedSectionEquiv S' U.compHaus).symm a) =
        p'.hom.app (op U.compHaus) ((toCondensedSectionEquiv S' U.compHaus).symm b) ↔
      a ≫ π = b ≫ π := by
    intro U a b
    rw [hker U a b]
    constructor
    · rintro ⟨c, rfl, rfl⟩
      ext u
      simp only [comp_apply, π]
      exact Quotient.sound ⟨c u, rfl, rfl⟩
    · intro hab
      let Pset : Set (U.compHaus × T') := {z | r₁ z.2 = a z.1 ∧ r₂ z.2 = b z.1}
      have hPclosed : IsClosed Pset :=
        (isClosed_eq (r₁.hom.hom.continuous.comp continuous_snd)
          (a.hom.hom.continuous.comp continuous_fst)).inter
        (isClosed_eq (r₂.hom.hom.continuous.comp continuous_snd)
          (b.hom.hom.continuous.comp continuous_fst))
      have : CompactSpace Pset := isCompact_iff_compactSpace.mp hPclosed.isCompact
      let P : CompHaus.{u} := CompHaus.of Pset
      let pr₁ : P ⟶ U.compHaus :=
        CompHausLike.ofHom _ ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
      let pr₂ : P ⟶ T' :=
        CompHausLike.ofHom _ ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩
      have hpr₁Surj : Function.Surjective pr₁ := by
        intro u
        have hu := ConcreteCategory.congr_hom hab u
        simp only [comp_apply, π] at hu
        have hRel : R (a u) (b u) := Quotient.exact hu
        obtain ⟨t, ht1, ht2⟩ := hRel
        exact ⟨⟨(u, t), ⟨ht1, ht2⟩⟩, rfl⟩
      have hpr₁Epi : Epi pr₁ := ((CompHaus.effectiveEpi_tfae pr₁).out 2 3).mpr hpr₁Surj
      let σ : U.compHaus ⟶ P := CompHaus.lift (𝟙 U.compHaus) pr₁
      have hσ : σ ≫ pr₁ = 𝟙 U.compHaus := CompHaus.lift_lifts (𝟙 U.compHaus) pr₁
      refine ⟨σ ≫ pr₂, ?_, ?_⟩
      · ext u
        have hmem := (σ u).2
        have hfst : (σ u).1.1 = u := by
          have hσu := ConcreteCategory.congr_hom hσ u
          simp only [comp_apply] at hσu
          exact hσu
        change r₁ (σ u).1.2 = a u
        rw [hmem.1, hfst]
      · ext u
        have hmem := (σ u).2
        have hfst : (σ u).1.1 = u := by
          have hσu := ConcreteCategory.congr_hom hσ u
          simp only [comp_apply] at hσu
          exact hσu
        change r₂ (σ u).1.2 = b u
        rw [hmem.2, hfst]
  -- Build a natural isomorphism on `Stoneanᵒᵖ` and transport along `StoneanCompHaus.equivalence`.
  let eApp (U : Stonean.{u}) :
      Q.toCondensed.obj.obj (op U.compHaus) ≃ X.obj.obj (op U.compHaus) := by
    have hSurjP : Function.Surjective (p'.hom.app (op U.compHaus)) :=
      (CondensedSet.epi_iff_surjective_on_stonean p').mp hp' U
    have hSurjπ : Function.Surjective ((compHausToCondensed.map π).hom.app (op U.compHaus)) :=
      (CondensedSet.epi_iff_surjective_on_stonean (compHausToCondensed.map π)).mp hπEpi U
    refine
      { toFun := fun qx => p'.hom.app (op U.compHaus) (hSurjπ qx).choose
        invFun := fun x =>
          (compHausToCondensed.map π).hom.app (op U.compHaus) (hSurjP x).choose
        left_inv := fun qx => ?_
        right_inv := fun x => ?_ }
    · set a := (hSurjπ qx).choose
      set b := (hSurjP (p'.hom.app (op U.compHaus) a)).choose
      have hab : p'.hom.app (op U.compHaus) b = p'.hom.app (op U.compHaus) a :=
        (hSurjP (p'.hom.app (op U.compHaus) a)).choose_spec
      have hπeq : toCondensedSectionEquiv S' U.compHaus b ≫ π =
          toCondensedSectionEquiv S' U.compHaus a ≫ π :=
        (hkerEq U _ _).mp hab
      apply (toCondensedSectionEquiv Q U.compHaus).injective
      calc
        toCondensedSectionEquiv Q U.compHaus
            ((compHausToCondensed.map π).hom.app (op U.compHaus) b)
            = toCondensedSectionEquiv S' U.compHaus b ≫ π := rfl
        _ = toCondensedSectionEquiv S' U.compHaus a ≫ π := hπeq
        _ = toCondensedSectionEquiv Q U.compHaus
              ((compHausToCondensed.map π).hom.app (op U.compHaus) a) := rfl
        _ = toCondensedSectionEquiv Q U.compHaus qx := by rw [(hSurjπ qx).choose_spec]
    · set a := (hSurjP x).choose
      set b := (hSurjπ ((compHausToCondensed.map π).hom.app (op U.compHaus) a)).choose
      have hπeq : toCondensedSectionEquiv S' U.compHaus b ≫ π =
          toCondensedSectionEquiv S' U.compHaus a ≫ π := by
        simpa [toCondensedSectionEquiv_map] using
          congrArg (toCondensedSectionEquiv Q U.compHaus)
            (hSurjπ ((compHausToCondensed.map π).hom.app (op U.compHaus) a)).choose_spec
      calc
        p'.hom.app (op U.compHaus) b = p'.hom.app (op U.compHaus) a :=
          (hkerEq U _ _).mpr hπeq
        _ = x := (hSurjP x).choose_spec
  have heApp_spec : ∀ (U : Stonean.{u}) (a : U.compHaus ⟶ S'),
      eApp U ((toCondensedSectionEquiv Q U.compHaus).symm (a ≫ π)) =
        p'.hom.app (op U.compHaus) ((toCondensedSectionEquiv S' U.compHaus).symm a) := by
    intro U a
    have hSurjπ : Function.Surjective ((compHausToCondensed.map π).hom.app (op U.compHaus)) :=
      (CondensedSet.epi_iff_surjective_on_stonean (compHausToCondensed.map π)).mp hπEpi U
    set b := (hSurjπ ((toCondensedSectionEquiv Q U.compHaus).symm (a ≫ π))).choose
    have hπeq : toCondensedSectionEquiv S' U.compHaus b ≫ π = a ≫ π := by
      simpa [toCondensedSectionEquiv_map] using
        congrArg (toCondensedSectionEquiv Q U.compHaus)
          (hSurjπ ((toCondensedSectionEquiv Q U.compHaus).symm (a ≫ π))).choose_spec
    exact (hkerEq U _ _).mpr hπeq
  let eNat : (Stonean.toCompHaus.op ⋙ Q.toCondensed.obj) ≅ (Stonean.toCompHaus.op ⋙ X.obj) :=
    NatIso.ofComponents (fun U => (eApp U.unop).toIso) (by
      intro U V f
      ext qx
      have hSurjπ : Function.Surjective
          ((compHausToCondensed.map π).hom.app (op U.unop.compHaus)) :=
        (CondensedSet.epi_iff_surjective_on_stonean (compHausToCondensed.map π)).mp hπEpi U.unop
      obtain ⟨aRaw, rfl⟩ := hSurjπ qx
      let a : U.unop.compHaus ⟶ S' := toCondensedSectionEquiv S' U.unop.compHaus aRaw
      change eApp V.unop ((toCondensedSectionEquiv Q V.unop.compHaus).symm
          ((Stonean.toCompHaus.map f.unop ≫ a) ≫ π)) =
        X.obj.map (Stonean.toCompHaus.map f.unop).op
          (eApp U.unop ((toCondensedSectionEquiv Q U.unop.compHaus).symm (a ≫ π)))
      rw [heApp_spec V.unop (Stonean.toCompHaus.map f.unop ≫ a), heApp_spec U.unop a]
      have hnat := ConcreteCategory.congr_hom
        (p'.hom.naturality (Stonean.toCompHaus.map f.unop).op)
        ((toCondensedSectionEquiv S' U.unop.compHaus).symm a)
      simp only [comp_apply] at hnat
      have hmap : S'.toCondensed.obj.map (Stonean.toCompHaus.map f.unop).op
          ((toCondensedSectionEquiv S' U.unop.compHaus).symm a) =
          (toCondensedSectionEquiv S' V.unop.compHaus).symm
            (Stonean.toCompHaus.map f.unop ≫ a) := rfl
      rw [← hmap]
      exact hnat)
  let eqv := Condensed.StoneanCompHaus.equivalence (Type (u + 1))
  let eStonean : eqv.inverse.obj Q.toCondensed ≅ eqv.inverse.obj X :=
    ObjectProperty.isoMk _ eNat
  let eCond : Q.toCondensed ≅ X :=
    (eqv.counitIso.app Q.toCondensed).symm ≪≫ eqv.functor.mapIso eStonean ≪≫
      eqv.counitIso.app X
  exact ⟨Q, ⟨eCond⟩⟩

/-- `compHausToQcqs` is essentially surjective. -/
lemma qcqs_compHausToQcqs_essSurj : compHausToQcqs.{u}.EssSurj := by
  constructor
  intro X
  obtain ⟨Q, ⟨e⟩⟩ := exists_compHaus_iso_of_qcqs X.obj X.property.1 X.property.2
  exact ⟨Q, ⟨ObjectProperty.isoMk _ e⟩⟩

/-- `compHausToQcqs` is an equivalence of categories. -/
lemma qcqs_compHausToQcqs_isEquivalence : compHausToQcqs.{u}.IsEquivalence :=
  have : compHausToQcqs.{u}.Faithful := qcqs_compHausToQcqs_faithful
  have : compHausToQcqs.{u}.Full := qcqs_compHausToQcqs_full
  have : compHausToQcqs.{u}.EssSurj := qcqs_compHausToQcqs_essSurj
  Functor.IsEquivalence.mk

/-- The Clausen--Scholze equivalence between quasicompact quasiseparated condensed sets and
compact Hausdorff spaces: `QcqsCondensedSet.{u} ≌ CompHaus.{u}`. -/
@[expose] noncomputable def qcqsCondensedSetEquivCompHaus :
    QcqsCondensedSet.{u} ≌ CompHaus.{u} :=
  have : compHausToQcqs.{u}.IsEquivalence := qcqs_compHausToQcqs_isEquivalence
  compHausToQcqs.asEquivalence.symm

@[simp]
lemma qcqsCondensedSetEquivCompHaus_inverse_obj_obj (S : CompHaus.{u}) :
    (qcqsCondensedSetEquivCompHaus.inverse.obj S).obj = S.toCondensed :=
  rfl

@[simp]
lemma qcqsCondensedSetEquivCompHaus_inverse_map_hom {S T : CompHaus.{u}} (f : S ⟶ T) :
    (qcqsCondensedSetEquivCompHaus.inverse.map f).hom = compHausToCondensed.map f :=
  rfl

/-- Applying the equivalence functor to `S.toCondensed` recovers `S` up to canonical
isomorphism. -/
noncomputable def qcqsCondensedSetEquivCompHausFunctorCompHaus (S : CompHaus.{u}) :
    qcqsCondensedSetEquivCompHaus.functor.obj (compHausToQcqs.obj S) ≅ S :=
  qcqsCondensedSetEquivCompHaus.counitIso.app S

/-- Re-embedding the compact Hausdorff space associated to a `qcqs` condensed set recovers it
up to canonical isomorphism. -/
noncomputable def qcqsCondensedSetEquivCompHausToCondensedIso (X : QcqsCondensedSet.{u}) :
    (qcqsCondensedSetEquivCompHaus.functor.obj X).toCondensed ≅ X.obj :=
  (ObjectProperty.ι qcqsObjectProperty.{u}).mapIso
    (qcqsCondensedSetEquivCompHaus.unitIso.app X).symm

/-! ### Section 6: Filtered Colimit of QCQS Subobjects of a Quasiseparated Condensed Set -/

/-- A `qcqs` subobject of a condensed set `X`, represented as a subfunctor of `X.obj` which is a
sheaf and is both quasicompact and quasiseparated. -/
@[ext]
structure QcqsSubobject (X : CondensedSet.{u}) : Type (u + 1) where
  /-- The underlying subfunctor of `X.obj`. -/
  subfunctor : Subfunctor X.obj
  /-- The subfunctor is a sheaf for the coherent topology on `CompHaus`. -/
  isSheaf : Presheaf.IsSheaf (coherentTopology CompHaus.{u}) subfunctor.toFunctor
  /-- The subsheaf is quasicompact. -/
  isQuasicompact : IsQuasicompactCondensed ⟨subfunctor.toFunctor, isSheaf⟩
  /-- The subsheaf is quasiseparated. -/
  isQuasiseparated : IsQuasiseparatedCondensed ⟨subfunctor.toFunctor, isSheaf⟩

/-- The partial order on `QcqsSubobject X` inherited from inclusion of subfunctors. -/
instance instPartialOrderQcqsSubobject (X : CondensedSet.{u}) :
    PartialOrder (QcqsSubobject X) :=
  PartialOrder.lift QcqsSubobject.subfunctor fun _ _ h => QcqsSubobject.ext h

lemma qcqsSubobject_le_iff {X : CondensedSet.{u}} (Y₁ Y₂ : QcqsSubobject X) :
    Y₁ ≤ Y₂ ↔ Y₁.subfunctor ≤ Y₂.subfunctor :=
  Iff.rfl

/-- The condensed set underlying a `qcqs` subobject of `X`. -/
@[expose] def QcqsSubobject.toCondensed {X : CondensedSet.{u}} (Y : QcqsSubobject X) :
    CondensedSet.{u} :=
  ⟨Y.subfunctor.toFunctor, Y.isSheaf⟩

/-- The canonical monomorphism `Y.toCondensed ⟶ X`. -/
@[expose] def QcqsSubobject.ι {X : CondensedSet.{u}} (Y : QcqsSubobject X) :
    Y.toCondensed ⟶ X :=
  ⟨Y.subfunctor.ι⟩

/-- The inclusion `Y.ι : Y.toCondensed ⟶ X` is a monomorphism. -/
theorem qcqsSubobject_mono_ι {X : CondensedSet.{u}} (Y : QcqsSubobject X) : Mono Y.ι := by
  constructor
  intro Z f g h
  apply Condensed.hom_ext
  intro U
  have h' : f.hom ≫ Y.subfunctor.ι = g.hom ≫ Y.subfunctor.ι := congrArg (fun k => k.hom) h
  have hfg : f.hom = g.hom := (cancel_mono Y.subfunctor.ι).mp h'
  exact congrArg (fun k => k.app U) hfg

/-- Every `qcqs` subobject defines an object of `QcqsCondensedSet.{u}`. -/
@[expose] def QcqsSubobject.toQcqs {X : CondensedSet.{u}} (Y : QcqsSubobject X) :
    QcqsCondensedSet.{u} :=
  ⟨Y.toCondensed, ⟨Y.isQuasicompact, Y.isQuasiseparated⟩⟩

/-- For a quasiseparated condensed set `X`, any quasicompact subsheaf of `X` is automatically
quasiseparated and hence defines an element of `QcqsSubobject X`. -/
def QcqsSubobject.ofQuasicompact {X : CondensedSet.{u}} (hX : IsQuasiseparatedCondensed X)
    (G : Subfunctor X.obj)
    (hSh : Presheaf.IsSheaf (coherentTopology CompHaus.{u}) G.toFunctor)
    (hqc : IsQuasicompactCondensed ⟨G.toFunctor, hSh⟩) : QcqsSubobject X where
  subfunctor := G
  isSheaf := hSh
  isQuasicompact := hqc
  isQuasiseparated := by
    have hmono : Mono (ObjectProperty.homMk G.ι : (⟨G.toFunctor, hSh⟩ : CondensedSet.{u}) ⟶ X) :=
      (sheafToPresheaf (coherentTopology CompHaus.{u}) (Type (u + 1))).mono_of_mono_map
        (by dsimp; infer_instance)
    exact @isQuasiseparatedCondensed_of_mono _ X
      (ObjectProperty.homMk G.ι : (⟨G.toFunctor, hSh⟩ : CondensedSet.{u}) ⟶ X) hmono hX

/-- The sheaf image of any morphism `f : A ⟶ X` from a quasicompact condensed set `A` into a
quasiseparated condensed set `X` defines a `qcqs` subobject of `X`. -/
def QcqsSubobject.ofImage {X A : CondensedSet.{u}} (hX : IsQuasiseparatedCondensed X)
    (f : A ⟶ X) (hA : IsQuasicompactCondensed A) : QcqsSubobject X :=
  QcqsSubobject.ofQuasicompact hX
    ((Subfunctor.range f.hom).sheafify (coherentTopology CompHaus.{u}))
    (Sheaf.image f).property
    (@isQuasicompactCondensed_of_epi A (Sheaf.image f) (Sheaf.toImage f) inferInstance hA)

/-- The diagram `QcqsSubobject X ⥤ CondensedSet.{u}` sending a `qcqs` subobject to its
underlying condensed set. -/
@[expose] def qcqsSubobjectDiagram (X : CondensedSet.{u}) :
    QcqsSubobject X ⥤ CondensedSet.{u} where
  obj Y := Y.toCondensed
  map {Y₁ Y₂} h := ⟨Subfunctor.homOfLe (leOfHom h)⟩
  map_id Y := by
    apply Condensed.hom_ext
    intro U
    rfl
  map_comp {Y₁ Y₂ Y₃} h₁ h₂ := by
    apply Condensed.hom_ext
    intro U
    rfl

/-- The diagram `QcqsSubobject X ⥤ QcqsCondensedSet.{u}` valued in `qcqs` condensed sets. -/
@[expose] def qcqsSubobjectQcqsDiagram (X : CondensedSet.{u}) :
    QcqsSubobject X ⥤ QcqsCondensedSet.{u} where
  obj Y := Y.toQcqs
  map {Y₁ Y₂} h := ⟨⟨Subfunctor.homOfLe (leOfHom h)⟩⟩
  map_id Y := by
    apply ObjectProperty.hom_ext
    apply Condensed.hom_ext
    intro U
    rfl
  map_comp {Y₁ Y₂ Y₃} h₁ h₂ := by
    apply ObjectProperty.hom_ext
    apply Condensed.hom_ext
    intro U
    rfl

/-- The diagram `QcqsSubobject X ⥤ CompHaus.{u}` obtained via `qcqsCondensedSetEquivCompHaus`. -/
@[expose] noncomputable def qcqsSubobjectCompHausDiagram (X : CondensedSet.{u}) :
    QcqsSubobject X ⥤ CompHaus.{u} :=
  qcqsSubobjectQcqsDiagram X ⋙ qcqsCondensedSetEquivCompHaus.functor

/-- Every transition morphism `Y₁ ≤ Y₂` in `QcqsSubobject X` corresponds under
`qcqsCondensedSetEquivCompHaus` to a closed embedding in `CompHaus.{u}`. -/
theorem qcqsSubobject_transition_isClosedEmbedding {X : CondensedSet.{u}}
    {Y₁ Y₂ : QcqsSubobject X} (h : Y₁ ≤ Y₂) :
    Topology.IsClosedEmbedding ((qcqsSubobjectCompHausDiagram X).map (homOfLE h)) := by
  let f : Y₁.toQcqs ⟶ Y₂.toQcqs := (qcqsSubobjectQcqsDiagram X).map (homOfLE h)
  have hfMono : Mono f := by
    constructor
    intro Z g₁ g₂ hg
    apply ObjectProperty.hom_ext
    apply Condensed.hom_ext
    intro U
    have h' : g₁.hom.hom ≫ Subfunctor.homOfLe h = g₂.hom.hom ≫ Subfunctor.homOfLe h :=
      congrArg (fun k => k.hom.hom) hg
    exact congrArg (fun k => k.app U) ((cancel_mono (Subfunctor.homOfLe h)).mp h')
  have hMapMono : Mono (qcqsCondensedSetEquivCompHaus.functor.map f) := inferInstance
  let g := (qcqsSubobjectCompHausDiagram X).map (homOfLE h)
  have hInj : Function.Injective g := by
    intro a b hab
    let pt : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
    let ca : pt ⟶ (qcqsSubobjectCompHausDiagram X).obj Y₁ :=
      CompHausLike.ofHom _ ⟨fun _ => a, continuous_const⟩
    let cb : pt ⟶ (qcqsSubobjectCompHausDiagram X).obj Y₁ :=
      CompHausLike.ofHom _ ⟨fun _ => b, continuous_const⟩
    have heq : ca ≫ g = cb ≫ g := by
      ext _
      exact hab
    have hcab : ca = cb :=
      (cancel_mono (qcqsCondensedSetEquivCompHaus.functor.map f)).mp heq
    exact ConcreteCategory.congr_hom hcab PUnit.unit
  exact g.hom.hom.continuous.isClosedEmbedding hInj

/-- The canonical cocone `qcqsSubobjectDiagram X ⟶ X`. -/
@[expose] def qcqsSubobjectCocone (X : CondensedSet.{u}) : Cocone (qcqsSubobjectDiagram X) where
  pt := X
  ι :=
    { app := fun Y => Y.ι
      naturality := fun {Y₁ Y₂} h => by
        apply Condensed.hom_ext
        intro U
        ext y
        rfl }

/-- The poset `QcqsSubobject X` of a quasiseparated condensed set is directed. -/
theorem qcqsSubobject_directed {X : CondensedSet.{u}} (hX : IsQuasiseparatedCondensed X)
    (Y₁ Y₂ : QcqsSubobject X) :
    ∃ Z : QcqsSubobject X, Y₁ ≤ Z ∧ Y₂ ≤ Z := by
  let f : Y₁.toCondensed ⨿ Y₂.toCondensed ⟶ X := coprod.desc Y₁.ι Y₂.ι
  have hqc : IsQuasicompactCondensed (Y₁.toCondensed ⨿ Y₂.toCondensed) :=
    isQuasicompactCondensed_coprod Y₁.isQuasicompact Y₂.isQuasicompact
  let Z : QcqsSubobject X := QcqsSubobject.ofImage hX f hqc
  refine ⟨Z, ?_, ?_⟩
  · change Y₁.subfunctor ≤ (Subfunctor.range f.hom).sheafify (coherentTopology CompHaus.{u})
    calc
      Y₁.subfunctor = Subfunctor.range Y₁.subfunctor.ι := (Subfunctor.range_ι _).symm
      _ = Subfunctor.range ((coprod.inl : Y₁.toCondensed ⟶ _).hom ≫ f.hom) := by
            have h1 : (coprod.inl : Y₁.toCondensed ⟶ Y₁.toCondensed ⨿ Y₂.toCondensed) ≫ f = Y₁.ι :=
              coprod.inl_desc Y₁.ι Y₂.ι
            rw [show Y₁.subfunctor.ι = Y₁.ι.hom from rfl, ← h1]
            rfl
      _ ≤ Subfunctor.range f.hom := Subfunctor.range_comp_le _ _
      _ ≤ (Subfunctor.range f.hom).sheafify _ := Subfunctor.le_sheafify _ _
  · change Y₂.subfunctor ≤ (Subfunctor.range f.hom).sheafify (coherentTopology CompHaus.{u})
    calc
      Y₂.subfunctor = Subfunctor.range Y₂.subfunctor.ι := (Subfunctor.range_ι _).symm
      _ = Subfunctor.range ((coprod.inr : Y₂.toCondensed ⟶ _).hom ≫ f.hom) := by
            have h2 : (coprod.inr : Y₂.toCondensed ⟶ Y₁.toCondensed ⨿ Y₂.toCondensed) ≫ f = Y₂.ι :=
              coprod.inr_desc Y₁.ι Y₂.ι
            rw [show Y₂.subfunctor.ι = Y₂.ι.hom from rfl, ← h2]
            rfl
      _ ≤ Subfunctor.range f.hom := Subfunctor.range_comp_le _ _
      _ ≤ (Subfunctor.range f.hom).sheafify _ := Subfunctor.le_sheafify _ _

/-- The poset `QcqsSubobject X` of a quasiseparated condensed set is filtered. -/
theorem isFiltered_qcqsSubobject {X : CondensedSet.{u}} (hX : IsQuasiseparatedCondensed X) :
    IsFiltered (QcqsSubobject X) := by
  have hne : Nonempty (QcqsSubobject X) :=
    ⟨QcqsSubobject.ofImage hX (initial.to X) isQuasicompactCondensed_initial⟩
  refine
    { cocone_objs := fun Y₁ Y₂ => by
        obtain ⟨Z, h₁, h₂⟩ := qcqsSubobject_directed hX Y₁ Y₂
        exact ⟨Z, homOfLE h₁, homOfLE h₂, trivial⟩
      cocone_maps := fun {Y₁ Y₂} f g => by
        exact ⟨Y₂, 𝟙 Y₂, by subsingleton⟩
      nonempty := hne }

/-- Every section `x ∈ X(S)` over `S : CompHaus.{u}` belongs to some `qcqs` subobject of `X`
when `X` is quasiseparated. -/
private lemma exists_qcqsSubobject_mem {X : CondensedSet.{u}} (hX : IsQuasiseparatedCondensed X)
    (S : CompHaus.{u}) (x : X.obj.obj (op S)) :
    ∃ Y : QcqsSubobject X, x ∈ Y.subfunctor.obj (op S) := by
  let fx : S.toCondensed ⟶ X := (toCondensedHomEquiv S X).symm x
  let Y : QcqsSubobject X := QcqsSubobject.ofImage hX fx (isQuasicompactCondensed_compHaus S)
  refine ⟨Y, ?_⟩
  apply Subfunctor.le_sheafify (coherentTopology CompHaus.{u}) (Subfunctor.range fx.hom) (op S)
  refine ⟨(toCondensedSectionEquiv S S).symm (𝟙 S), ?_⟩
  change toCondensedHomEquiv S X ((toCondensedHomEquiv S X).symm x) = x
  exact Equiv.apply_symm_apply _ x

/-- Every quasiseparated condensed set `X` is the filtered colimit of its `qcqs` subobjects. -/
noncomputable def quasiseparatedFilteredColimitCompactSubobjects {X : CondensedSet.{u}}
    (hX : IsQuasiseparatedCondensed X) :
    IsColimit (qcqsSubobjectCocone X) := by
  classical
  have hIndep : ∀ (s : Cocone (qcqsSubobjectDiagram X)) (S : CompHaus.{u})
      (x : X.obj.obj (op S)) (Y₁ Y₂ : QcqsSubobject X)
      (h₁ : x ∈ Y₁.subfunctor.obj (op S)) (h₂ : x ∈ Y₂.subfunctor.obj (op S)),
      (s.ι.app Y₁).hom.app (op S) ⟨x, h₁⟩ = (s.ι.app Y₂).hom.app (op S) ⟨x, h₂⟩ := by
    intro s S x Y₁ Y₂ h₁ h₂
    obtain ⟨W, hY₁W, hY₂W⟩ := qcqsSubobject_directed hX Y₁ Y₂
    have hw₁ := ConcreteCategory.congr_hom
      (congrArg (fun k => k.hom.app (op S)) (s.w (homOfLE hY₁W))) ⟨x, h₁⟩
    have hw₂ := ConcreteCategory.congr_hom
      (congrArg (fun k => k.hom.app (op S)) (s.w (homOfLE hY₂W))) ⟨x, h₂⟩
    exact hw₁.symm.trans hw₂
  refine
    { desc := fun s =>
        ⟨{
          app := fun U => TypeCat.ofHom fun x =>
            let hEx := exists_qcqsSubobject_mem hX U.unop x
            (s.ι.app hEx.choose).hom.app U ⟨x, hEx.choose_spec⟩
          naturality := fun {U V} f => by
            ext x
            let hEx := exists_qcqsSubobject_mem hX U.unop x
            let Y := hEx.choose
            have hxY : x ∈ Y.subfunctor.obj U := hEx.choose_spec
            have hfxY : X.obj.map f x ∈ Y.subfunctor.obj V := Y.subfunctor.map f hxY
            let hEx' := exists_qcqsSubobject_mem hX V.unop (X.obj.map f x)
            have hEq := hIndep s V.unop (X.obj.map f x) hEx'.choose Y hEx'.choose_spec hfxY
            change (s.ι.app hEx'.choose).hom.app V ⟨X.obj.map f x, hEx'.choose_spec⟩ =
              s.pt.obj.map f ((s.ι.app Y).hom.app U ⟨x, hxY⟩)
            rw [hEq]
            exact ConcreteCategory.congr_hom ((s.ι.app Y).hom.naturality f) ⟨x, hxY⟩
        }⟩
      fac := fun s Y => by
        apply Condensed.hom_ext
        intro U
        ext y
        let hEx := exists_qcqsSubobject_mem hX U.unop y.1
        exact hIndep s U.unop y.1 hEx.choose Y hEx.choose_spec y.2
      uniq := fun s m hm => by
        apply Condensed.hom_ext
        intro U
        ext x
        let hEx := exists_qcqsSubobject_mem hX U.unop x
        have hY := ConcreteCategory.congr_hom
          (congrArg (fun k => k.hom.app U) (hm hEx.choose)) ⟨x, hEx.choose_spec⟩
        exact hY }

/-- For a quasiseparated condensed set `X`, the diagram `qcqsSubobjectDiagram X` has a colimit
isomorphic to `X`. -/
theorem qcqsSubobject_hasColimit {X : CondensedSet.{u}} (hX : IsQuasiseparatedCondensed X) :
    HasColimit (qcqsSubobjectDiagram X) :=
  HasColimit.mk ⟨qcqsSubobjectCocone X, quasiseparatedFilteredColimitCompactSubobjects hX⟩

/-- Explicit isomorphism `colimit (qcqsSubobjectDiagram X) ≅ X` for a quasiseparated condensed
set `X`. -/
noncomputable def qcqsSubobjectColimitIso {X : CondensedSet.{u}}
    (hX : IsQuasiseparatedCondensed X) [HasColimit (qcqsSubobjectDiagram X)] :
    colimit (qcqsSubobjectDiagram X) ≅ X :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit (qcqsSubobjectDiagram X))
    (quasiseparatedFilteredColimitCompactSubobjects hX)

/-! ### Section 7: Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the one-point compact Hausdorff space `CompHaus.of PUnit` defines a
`qcqs` condensed set whose `qcqs` subobject poset is filtered and has `PUnit.toCondensed` as
its colimit. -/
theorem qcqs_witness_punit :
    IsQuasicompactCondensed (CompHaus.of PUnit.{u + 1}).toCondensed ∧
    IsQuasiseparatedCondensed (CompHaus.of PUnit.{u + 1}).toCondensed ∧
    IsFiltered (QcqsSubobject (CompHaus.of PUnit.{u + 1}).toCondensed) :=
  ⟨isQuasicompactCondensed_compHaus _,
    isQuasiseparatedCondensed_compHaus _,
    isFiltered_qcqsSubobject (isQuasiseparatedCondensed_compHaus _)⟩

/-- Non-vacuity witness: the two-point discrete compact Hausdorff space `CompHaus.of (ULift Bool)`
is nontrivial, `qcqs`, and admits a filtered `qcqs` subobject poset. -/
theorem qcqs_witness_bool :
    IsQuasicompactCondensed (CompHaus.of (ULift.{u} Bool)).toCondensed ∧
    IsQuasiseparatedCondensed (CompHaus.of (ULift.{u} Bool)).toCondensed ∧
    IsFiltered (QcqsSubobject (CompHaus.of (ULift.{u} Bool)).toCondensed) ∧
    Nontrivial ((CompHaus.of (ULift.{u} Bool)).toCondensed.obj.obj
      (op (CompHaus.of PUnit.{u + 1}))) := by
  refine ⟨isQuasicompactCondensed_compHaus _, isQuasiseparatedCondensed_compHaus _,
    isFiltered_qcqsSubobject (isQuasiseparatedCondensed_compHaus _), ?_⟩
  let pt : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  let sTrue : (CompHaus.of (ULift.{u} Bool)).toCondensed.obj.obj (op pt) :=
    (toCondensedSectionEquiv _ pt).symm
      (CompHausLike.ofHom _ ⟨fun _ => ULift.up true, continuous_const⟩)
  let sFalse : (CompHaus.of (ULift.{u} Bool)).toCondensed.obj.obj (op pt) :=
    (toCondensedSectionEquiv _ pt).symm
      (CompHausLike.ofHom _ ⟨fun _ => ULift.up false, continuous_const⟩)
  refine ⟨⟨sTrue, sFalse, fun h => ?_⟩⟩
  have h1 := ConcreteCategory.congr_hom (congrArg (toCondensedSectionEquiv _ pt) h) PUnit.unit
  simp only [sTrue, sFalse, Equiv.apply_symm_apply] at h1
  exact Bool.noConfusion (congrArg ULift.down h1)

end PaperLib.Condensed.QcqsSequentialPyknotic
