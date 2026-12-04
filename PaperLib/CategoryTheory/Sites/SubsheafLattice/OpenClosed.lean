/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Sites.HeytingSieve.Basic
public import Mathlib.CategoryTheory.Sites.Closed

import PaperLib.CategoryTheory.Sites.HeytingSieve.LawvereTierney

/-!
# Open and Closed Complementary Grothendieck Topologies of a Subterminal Presheaf

This module develops the Artin–Grothendieck open and closed complementary Grothendieck topologies
associated to a subterminal presheaf `U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)`:

- **Pullback-invariant subterminal sieves**: `PaperLib.CategoryTheory.Subfunctor.subterminalSieve`
  associates to each object `X : C` the sieve of arrows `f : Y ⟶ X` with
  `PUnit.unit ∈ U.obj (op Y)`, satisfying
  `(subterminalSieve U X).pullback u = subterminalSieve U W`.
- **Open and closed Grothendieck topologies and closure formulas**:
  `PaperLib.CategoryTheory.GrothendieckTopology.openOfSubterminal` and
  `PaperLib.CategoryTheory.GrothendieckTopology.closedOfSubterminal` have explicit closures
  `subterminalSieve U X ⇨ S` and `subterminalSieve U X ⊔ S`, and their joins with any
  `J : GrothendieckTopology C` have explicit closures `subterminalSieve U X ⇨ J.close S` and
  `J.close (subterminalSieve U X ⊔ S)`.
- **Artin–Grothendieck complementary meet and join identities and `Fin 2` separation**:
  `(J ⊔ openOfSubterminal U) ⊓ (J ⊔ closedOfSubterminal U) = J` for every `J` and `U`,
  specializing to `openOfSubterminal U ⊓ closedOfSubterminal U = ⊥`, together with the
  complementary join `openOfSubterminal U ⊔ closedOfSubterminal U = ⊤`. On `Fin 2`,
  `PaperLib.CategoryTheory.Subfunctor.finTwoBotSubterminal` produces four pairwise distinct
  Grothendieck topologies `⊥`, `openOfSubterminal U`, `closedOfSubterminal U`, `⊤`.

All definitions and theorems are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.Subfunctor.subterminalSieve`: pullback-invariant sieve on `X`
  associated to a subterminal presheaf `U`.
* `PaperLib.CategoryTheory.GrothendieckTopology.openOfSubterminal`,
  `PaperLib.CategoryTheory.GrothendieckTopology.closedOfSubterminal`: open and closed Grothendieck
  topologies associated to a subterminal presheaf `U`.
* `PaperLib.CategoryTheory.Subfunctor.finTwoBotSubterminal`: canonical nontrivial subterminal
  presheaf on the walking arrow category `Fin 2`.

## Main results

* `PaperLib.CategoryTheory.Subfunctor.subterminalSieve_apply`,
  `PaperLib.CategoryTheory.Subfunctor.pullback_subterminalSieve`,
  `PaperLib.CategoryTheory.Subfunctor.subterminalSieve_eq_top_of_mem`,
  `PaperLib.CategoryTheory.Subfunctor.subterminalSieve_top`,
  `PaperLib.CategoryTheory.Subfunctor.subterminalSieve_bot`: membership, pullback invariance, and
  extremal evaluations of `subterminalSieve`.
* `PaperLib.CategoryTheory.GrothendieckTopology.mem_openOfSubterminal_iff`,
  `PaperLib.CategoryTheory.GrothendieckTopology.mem_closedOfSubterminal_iff`: covering criteria for
  `openOfSubterminal U` and `closedOfSubterminal U`.
* `PaperLib.CategoryTheory.GrothendieckTopology.close_openOfSubterminal`,
  `PaperLib.CategoryTheory.GrothendieckTopology.close_closedOfSubterminal`,
  `PaperLib.CategoryTheory.GrothendieckTopology.close_sup_openOfSubterminal`,
  `PaperLib.CategoryTheory.GrothendieckTopology.close_sup_closedOfSubterminal`: explicit universal
  closure formulas for `openOfSubterminal U`, `closedOfSubterminal U`, and their joins with `J`.
* `PaperLib.CategoryTheory.GrothendieckTopology.openOfSubterminal_top`,
  `PaperLib.CategoryTheory.GrothendieckTopology.openOfSubterminal_bot`,
  `PaperLib.CategoryTheory.GrothendieckTopology.closedOfSubterminal_top`,
  `PaperLib.CategoryTheory.GrothendieckTopology.closedOfSubterminal_bot`: extremal evaluations of
  `openOfSubterminal` and `closedOfSubterminal`.
* `PaperLib.CategoryTheory.GrothendieckTopology.sup_openOfSubterminal_inf_sup_closedOfSubterminal`,
  `PaperLib.CategoryTheory.GrothendieckTopology.openOfSubterminal_inf_closedOfSubterminal`,
  `PaperLib.CategoryTheory.GrothendieckTopology.openOfSubterminal_sup_closedOfSubterminal`:
  Artin–Grothendieck complementary meet and join identities.
* `PaperLib.CategoryTheory.Subfunctor.mem_finTwoBotSubterminal_obj`,
  `PaperLib.CategoryTheory.Subfunctor.subterminalSieve_finTwoBotSubterminal_zero`,
  `PaperLib.CategoryTheory.Subfunctor.subterminalSieve_finTwoBotSubterminal_one`,
  `PaperLib.CategoryTheory.GrothendieckTopology.openOfSubterminal_sup_closedOfSubterminal_finTwo`,
  `PaperLib.CategoryTheory.GrothendieckTopology.pairwise_ne_finTwoBotSubterminal`: explicit sieve
  evaluations and four-element separation on `Fin 2`.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Séminaire de géométrie algébrique du Bois-Marie
  1963–1964. Théorie des topos et cohomologie étale des schémas (SGA 4), Tome 1: Théorie des topos,
  Exposés I à IV*][sga-4-tome-1] (1972), Lecture Notes in Mathematics 269, Exposé IV, § 9,
  doi:10.1007/bfb0081551, Zbl 0234.00007.
* [P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*][Elephant] (2002), Oxford
  University Press 1, Part A, Section A4.5 (A4.5.1–A4.5.8), ISBN 978-0-19-853425-9.

## Tags

Grothendieck topology, subterminal presheaf, open topology, closed topology, universal closure
-/

public section

universe v u

open CategoryTheory Opposite
open CategoryTheory.GrothendieckTopology (UniversalClosureOperator mem_sInf close_eq_top_iff_mem
  bot_covering top_covering bot_lt_top_iff_nonempty orderIsoUniversalClosureOperator
  orderIsoUniversalClosureOperator_apply toUniversalClosureOperator_cl_apply)
open CategoryTheory.GrothendieckTopology renaming eq_top_iff → grothendieckTopology_eq_top_iff

namespace PaperLib.CategoryTheory

/-! ### 1. Open and closed Grothendieck topologies of a subterminal presheaf -/

section OpenClosedSubterminal

variable {C : Type u} [Category.{v} C]

namespace Subfunctor

/-- Pullback-invariant sieve on `X` associated to a subterminal presheaf
`U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)`: `f : Y ⟶ X` belongs to
`subterminalSieve U X` iff `PUnit.unit ∈ U.obj (op Y)`. -/
@[expose]
def subterminalSieve (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) (X : C) : Sieve X where
  arrows Y _ := PUnit.unit ∈ U.obj (op Y)
  downward_closed hY g := U.map g.op hY

/-- Evaluation of `subterminalSieve U X` on a morphism `f : Y ⟶ X`. -/
@[simp, grind =]
theorem subterminalSieve_apply (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) {X Y : C}
    (f : Y ⟶ X) :
    subterminalSieve U X f ↔ PUnit.unit ∈ U.obj (op Y) := Iff.rfl

/-- Pulling back `subterminalSieve U X` along `u : W ⟶ X` gives `subterminalSieve U W`. -/
@[simp]
theorem pullback_subterminalSieve (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) {W X : C}
    (u : W ⟶ X) :
    (subterminalSieve U X).pullback u = subterminalSieve U W :=
  Sieve.ext fun _ _ ↦ Iff.rfl

/-- Whenever `PUnit.unit ∈ U.obj (op X)`, `subterminalSieve U X = ⊤`. -/
theorem subterminalSieve_eq_top_of_mem {U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)} {X : C}
    (hX : PUnit.unit ∈ U.obj (op X)) : subterminalSieve U X = ⊤ :=
  Sieve.id_mem_iff_eq_top.1 hX

/-- The subterminal sieve associated to `⊤` is `⊤` on every object `X`. -/
@[simp]
theorem subterminalSieve_top (X : C) :
    subterminalSieve (⊤ : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) X = ⊤ :=
  subterminalSieve_eq_top_of_mem trivial

/-- The subterminal sieve associated to `⊥` is `⊥` on every object `X`. -/
@[simp]
theorem subterminalSieve_bot (X : C) :
    subterminalSieve (⊥ : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) X = ⊥ :=
  Sieve.ext fun _ _ ↦ Iff.rfl

end Subfunctor

namespace GrothendieckTopology

/-- The open Grothendieck topology associated to a subterminal presheaf
`U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)`: `S ∈ openOfSubterminal U X` iff
`Subfunctor.subterminalSieve U X ≤ S`. -/
def openOfSubterminal (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) :
    GrothendieckTopology C where
  sieves X := { S | Subfunctor.subterminalSieve U X ≤ S }
  top_mem' _ _ _ _ := trivial
  pullback_stable' _ _ _ f hS :=
    (Subfunctor.pullback_subterminalSieve U f).symm.trans_le (Sieve.pullback_monotone f hS)
  transitive' _ _ hS _ hR _ f hf :=
    (Sieve.mem_iff_pullback_eq_top f).2 <|
      top_unique ((Subfunctor.subterminalSieve_eq_top_of_mem hf).symm.trans_le (hR (hS _ hf)))

/-- Covering criterion for `openOfSubterminal U`. -/
@[simp, grind =]
theorem mem_openOfSubterminal_iff (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) {X : C}
    {S : Sieve X} :
    S ∈ openOfSubterminal U X ↔ Subfunctor.subterminalSieve U X ≤ S := Iff.rfl

/-- The closed Grothendieck topology associated to a subterminal presheaf
`U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)`: `S ∈ closedOfSubterminal U X` iff
`Subfunctor.subterminalSieve U X ⊔ S = ⊤`. -/
def closedOfSubterminal (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) :
    GrothendieckTopology C where
  sieves X := { S | Subfunctor.subterminalSieve U X ⊔ S = ⊤ }
  top_mem' _ := sup_top_eq _
  pullback_stable' _ _ S f hS := by
    rw [Set.mem_ofPred_eq] at hS ⊢
    rw [← Subfunctor.pullback_subterminalSieve U f, ← Sieve.pullback_sup, hS, Sieve.pullback_top]
  transitive' X S hS R hR := by
    rw [Set.mem_ofPred_eq] at hS ⊢
    refine top_unique (hS ▸ sup_le le_sup_left fun Y f hf ↦ ?_)
    by_cases hY : PUnit.unit ∈ U.obj (op Y)
    · exact Or.inl hY
    · refine Or.inr ?_
      have htop : Subfunctor.subterminalSieve U Y ⊔ R.pullback f = ⊤ := hR hf
      have hid : (Subfunctor.subterminalSieve U Y ⊔ R.pullback f) (𝟙 Y) := by
        rw [htop]; trivial
      rcases hid with hU | hRf
      · exact False.elim (hY hU)
      · rwa [Sieve.pullback_apply, Category.id_comp] at hRf

/-- Covering criterion for `closedOfSubterminal U`. -/
@[simp, grind =]
theorem mem_closedOfSubterminal_iff (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) {X : C}
    {S : Sieve X} :
    S ∈ closedOfSubterminal U X ↔ Subfunctor.subterminalSieve U X ⊔ S = ⊤ := Iff.rfl

/-- The open Grothendieck topology of `⊤` is `⊥`. -/
@[simp]
theorem openOfSubterminal_top :
    openOfSubterminal (⊤ : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) = ⊥ := by
  refine le_antisymm (fun X S hS ↦ bot_covering.2 ?_) bot_le
  rw [mem_openOfSubterminal_iff, Subfunctor.subterminalSieve_top, top_le_iff] at hS
  exact hS

/-- The open Grothendieck topology of `⊥` is `⊤`. -/
@[simp]
theorem openOfSubterminal_bot :
    openOfSubterminal (⊥ : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) = ⊤ := by
  rw [grothendieckTopology_eq_top_iff]
  intro X
  simp only [mem_openOfSubterminal_iff, Subfunctor.subterminalSieve_bot, le_rfl]

/-- The closed Grothendieck topology of `⊤` is `⊤`. -/
@[simp]
theorem closedOfSubterminal_top :
    closedOfSubterminal (⊤ : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) = ⊤ := by
  rw [grothendieckTopology_eq_top_iff]
  intro X
  simp only [mem_closedOfSubterminal_iff, Subfunctor.subterminalSieve_top, top_sup_eq]

/-- The closed Grothendieck topology of `⊥` is `⊥`. -/
@[simp]
theorem closedOfSubterminal_bot :
    closedOfSubterminal (⊥ : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) = ⊥ := by
  refine le_antisymm (fun X S hS ↦ bot_covering.2 ?_) bot_le
  rw [mem_closedOfSubterminal_iff, Subfunctor.subterminalSieve_bot, bot_sup_eq] at hS
  exact hS

/-- Explicit closure formula for `openOfSubterminal U`:
`(openOfSubterminal U).close S = Subfunctor.subterminalSieve U X ⇨ S`. -/
@[simp]
theorem close_openOfSubterminal (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) {X : C}
    (S : Sieve X) :
    (openOfSubterminal U).close S = Subfunctor.subterminalSieve U X ⇨ S := by
  ext Y f
  change S.pullback f ∈ openOfSubterminal U Y ↔ (Subfunctor.subterminalSieve U X ⇨ S) f
  rw [mem_openOfSubterminal_iff, Sieve.mem_himp_iff_pullback_le,
    Subfunctor.pullback_subterminalSieve]

/-- Explicit closure formula for `closedOfSubterminal U`:
`(closedOfSubterminal U).close S = Subfunctor.subterminalSieve U X ⊔ S`. -/
@[simp]
theorem close_closedOfSubterminal (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) {X : C}
    (S : Sieve X) :
    (closedOfSubterminal U).close S = Subfunctor.subterminalSieve U X ⊔ S := by
  ext Y f
  change S.pullback f ∈ closedOfSubterminal U Y ↔ (Subfunctor.subterminalSieve U X ⊔ S) f
  rw [mem_closedOfSubterminal_iff, ← Subfunctor.pullback_subterminalSieve U f,
    ← Sieve.pullback_sup, Sieve.mem_iff_pullback_eq_top]

private def supOpenUniversalClosureOperator (J : GrothendieckTopology C)
    (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) :
    UniversalClosureOperator C where
  cl X :=
    { toFun S := Subfunctor.subterminalSieve U X ⇨ J.close S
      monotone' _ _ h := himp_le_himp_left (J.monotone_close h)
      le_closure' S := (J.le_close S).trans le_himp
      idempotent' S := by
        change Subfunctor.subterminalSieve U X ⇨ J.close (Subfunctor.subterminalSieve U X ⇨
            J.close S) =
          Subfunctor.subterminalSieve U X ⇨ J.close S
        rw [J.close_eq_self_of_isClosed (J.close_isClosed S).himp, himp_himp, inf_idem] }
  pullback_cl _ _ f S := by
    change Subfunctor.subterminalSieve U _ ⇨ J.close (S.pullback f) =
      (Subfunctor.subterminalSieve U _ ⇨ J.close S).pullback f
    rw [Sieve.pullback_himp, Subfunctor.pullback_subterminalSieve, J.pullback_close]

/-- Explicit closure formula for `J ⊔ openOfSubterminal U`:
`(J ⊔ openOfSubterminal U).close S = Subfunctor.subterminalSieve U X ⇨ J.close S`. -/
@[simp]
theorem close_sup_openOfSubterminal (J : GrothendieckTopology C)
    (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) {X : C} (S : Sieve X) :
    (J ⊔ openOfSubterminal U).close S = Subfunctor.subterminalSieve U X ⇨ J.close S := by
  have hsup : (orderIsoUniversalClosureOperator C) (J ⊔ openOfSubterminal U) =
      supOpenUniversalClosureOperator J U := by
    rw [map_sup]
    simp only [orderIsoUniversalClosureOperator_apply]
    refine le_antisymm (sup_le (fun _ _ ↦ le_himp) fun Y T ↦ ?_) fun Y T ↦ ?_
    · rw [toUniversalClosureOperator_cl_apply, close_openOfSubterminal]
      exact himp_le_himp_left (J.le_close T)
    · let c := J.toUniversalClosureOperator ⊔ (openOfSubterminal U).toUniversalClosureOperator
      have hJ : J.close T ≤ c.cl Y T := (le_sup_left : J.toUniversalClosureOperator ≤ c) Y T
      have hU : ∀ R : Sieve Y, Subfunctor.subterminalSieve U Y ⇨ R ≤ c.cl Y R := fun R ↦ by
        simpa only [toUniversalClosureOperator_cl_apply, close_openOfSubterminal] using
          (le_sup_right : (openOfSubterminal U).toUniversalClosureOperator ≤ c) Y R
      calc Subfunctor.subterminalSieve U Y ⇨ J.close T
        _ ≤ Subfunctor.subterminalSieve U Y ⇨ c.cl Y T := himp_le_himp_left hJ
        _ ≤ c.cl Y (c.cl Y T) := hU (c.cl Y T)
        _ = c.cl Y T := c.cl_idem T
  exact congrArg (fun c : UniversalClosureOperator C ↦ c.cl X S) hsup

private def supClosedUniversalClosureOperator (J : GrothendieckTopology C)
    (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) :
    UniversalClosureOperator C where
  cl X :=
    { toFun S := J.close (Subfunctor.subterminalSieve U X ⊔ S)
      monotone' _ _ h := J.monotone_close (sup_le_sup_left h _)
      le_closure' S := le_sup_right.trans (J.le_close _)
      idempotent' S := by
        change J.close (Subfunctor.subterminalSieve U X ⊔
            J.close (Subfunctor.subterminalSieve U X ⊔ S)) =
          J.close (Subfunctor.subterminalSieve U X ⊔ S)
        have hle : Subfunctor.subterminalSieve U X ≤
            J.close (Subfunctor.subterminalSieve U X ⊔ S) :=
          le_sup_left.trans (J.le_close _)
        rw [sup_of_le_right hle, J.close_close] }
  pullback_cl _ _ f S := by
    change J.close (Subfunctor.subterminalSieve U _ ⊔ S.pullback f) =
      (J.close (Subfunctor.subterminalSieve U _ ⊔ S)).pullback f
    rw [← J.pullback_close, Sieve.pullback_sup, Subfunctor.pullback_subterminalSieve]

/-- Explicit closure formula for `J ⊔ closedOfSubterminal U`:
`(J ⊔ closedOfSubterminal U).close S = J.close (Subfunctor.subterminalSieve U X ⊔ S)`. -/
@[simp]
theorem close_sup_closedOfSubterminal (J : GrothendieckTopology C)
    (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) {X : C} (S : Sieve X) :
    (J ⊔ closedOfSubterminal U).close S = J.close (Subfunctor.subterminalSieve U X ⊔ S) := by
  have hsup : (orderIsoUniversalClosureOperator C) (J ⊔ closedOfSubterminal U) =
      supClosedUniversalClosureOperator J U := by
    rw [map_sup]
    simp only [orderIsoUniversalClosureOperator_apply]
    refine le_antisymm
      (sup_le (fun _ _ ↦ J.monotone_close le_sup_right) fun Y T ↦ ?_) fun Y T ↦ ?_
    · rw [toUniversalClosureOperator_cl_apply, close_closedOfSubterminal]
      exact J.le_close _
    · let c := J.toUniversalClosureOperator ⊔ (closedOfSubterminal U).toUniversalClosureOperator
      have hJ : ∀ R : Sieve Y, J.close R ≤ c.cl Y R :=
        fun R ↦ (le_sup_left : J.toUniversalClosureOperator ≤ c) Y R
      have hU : Subfunctor.subterminalSieve U Y ⊔ T ≤ c.cl Y T := by
        simpa only [toUniversalClosureOperator_cl_apply, close_closedOfSubterminal] using
          (le_sup_right : (closedOfSubterminal U).toUniversalClosureOperator ≤ c) Y T
      calc J.close (Subfunctor.subterminalSieve U Y ⊔ T)
        _ ≤ c.cl Y (Subfunctor.subterminalSieve U Y ⊔ T) := hJ _
        _ ≤ c.cl Y (c.cl Y T) := c.monotone_cl Y hU
        _ = c.cl Y T := c.cl_idem T
  exact congrArg (fun c : UniversalClosureOperator C ↦ c.cl X S) hsup

/-- Artin–Grothendieck complementary meet identity: for every `J : GrothendieckTopology C` and
subterminal presheaf `U`, `(J ⊔ openOfSubterminal U) ⊓ (J ⊔ closedOfSubterminal U) = J`. -/
theorem sup_openOfSubterminal_inf_sup_closedOfSubterminal (J : GrothendieckTopology C)
    (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) :
    (J ⊔ openOfSubterminal U) ⊓ (J ⊔ closedOfSubterminal U) = J := by
  refine le_antisymm (fun X S hS ↦ ?_) (le_inf le_sup_left le_sup_left)
  have hmem : ∀ K ∈ ({J ⊔ openOfSubterminal U, J ⊔ closedOfSubterminal U} :
      Set (GrothendieckTopology C)), S ∈ K X := by
    rwa [← mem_sInf, sInf_pair]
  have h₁ : S ∈ (J ⊔ openOfSubterminal U) X := hmem _ (Set.mem_insert _ _)
  have h₂ : S ∈ (J ⊔ closedOfSubterminal U) X := hmem _ (Set.mem_insert_of_mem _ rfl)
  rw [← J.close_eq_top_iff_mem]
  have hc₁ : Subfunctor.subterminalSieve U X ⇨ J.close S = ⊤ := by
    rw [← close_sup_openOfSubterminal, close_eq_top_iff_mem]; exact h₁
  have hc₂ : J.close (Subfunctor.subterminalSieve U X ⊔ S) = ⊤ := by
    rw [← close_sup_closedOfSubterminal, close_eq_top_iff_mem]; exact h₂
  have hU : Subfunctor.subterminalSieve U X ≤ J.close S := by
    rwa [← top_inf_eq (Subfunctor.subterminalSieve U X), ← le_himp_iff, top_le_iff]
  exact top_unique (hc₂ ▸ (J.close_close S ▸ J.monotone_close (sup_le hU (J.le_close S))))

/-- The open and closed Grothendieck topologies of any subterminal presheaf `U` satisfy
`openOfSubterminal U ⊓ closedOfSubterminal U = ⊥`. -/
@[simp]
theorem openOfSubterminal_inf_closedOfSubterminal
    (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) :
    openOfSubterminal U ⊓ closedOfSubterminal U = ⊥ := by
  simpa only [bot_sup_eq] using sup_openOfSubterminal_inf_sup_closedOfSubterminal ⊥ U

/-- The open and closed Grothendieck topologies of any subterminal presheaf `U` satisfy
`openOfSubterminal U ⊔ closedOfSubterminal U = ⊤`. -/
@[simp]
theorem openOfSubterminal_sup_closedOfSubterminal
    (U : Subfunctor ((Functor.const Cᵒᵖ).obj PUnit)) :
    openOfSubterminal U ⊔ closedOfSubterminal U = ⊤ := by
  rw [grothendieckTopology_eq_top_iff]
  intro X
  rw [← close_eq_top_iff_mem, sup_comm, close_sup_openOfSubterminal,
    close_closedOfSubterminal, sup_bot_eq, himp_eq_top_iff]

end GrothendieckTopology

end OpenClosedSubterminal

/-! ### 2. Nontrivial separation witness on `Fin 2` -/

section FinTwoOpenClosedWitness

namespace Subfunctor

/-- The nontrivial subterminal presheaf `U` on `Fin 2` (`0 ⟶ 1`) with `U(0) = {()}` and
`U(1) = ∅`. -/
@[expose]
def finTwoBotSubterminal :
    Subfunctor ((Functor.const (Fin 2)ᵒᵖ).obj PUnit.{1}) where
  obj X := Set.ofPred fun _ ↦ X.unop = 0
  map f _ hX := nonpos_iff_eq_zero.mp (hX ▸ leOfHom f.unop)

/-- Membership characterization for `finTwoBotSubterminal.obj X`. -/
@[grind =]
theorem mem_finTwoBotSubterminal_obj {X : (Fin 2)ᵒᵖ} {x : PUnit.{1}} :
    x ∈ finTwoBotSubterminal.obj X ↔ X.unop = 0 := Iff.rfl

/-- At `0 : Fin 2`, `subterminalSieve finTwoBotSubterminal 0 = ⊤`. -/
@[simp]
theorem subterminalSieve_finTwoBotSubterminal_zero :
    subterminalSieve finTwoBotSubterminal (0 : Fin 2) = ⊤ :=
  subterminalSieve_eq_top_of_mem (X := (0 : Fin 2)) rfl

/-- At `1 : Fin 2`, `subterminalSieve finTwoBotSubterminal 1` is `Sieve.finTwoBotArrowSieve`
(`{0 ⟶ 1}`). -/
@[simp]
theorem subterminalSieve_finTwoBotSubterminal_one :
    subterminalSieve finTwoBotSubterminal (1 : Fin 2) = Sieve.finTwoBotArrowSieve :=
  rfl

end Subfunctor

namespace GrothendieckTopology

/-- Specialization of `openOfSubterminal_sup_closedOfSubterminal` to `Fin 2` with
`U = Subfunctor.finTwoBotSubterminal`. -/
theorem openOfSubterminal_sup_closedOfSubterminal_finTwo :
    openOfSubterminal Subfunctor.finTwoBotSubterminal ⊔
      closedOfSubterminal Subfunctor.finTwoBotSubterminal = ⊤ :=
  openOfSubterminal_sup_closedOfSubterminal Subfunctor.finTwoBotSubterminal

/-- Separation theorem on `GrothendieckTopology (Fin 2)`: `⊥`,
`openOfSubterminal Subfunctor.finTwoBotSubterminal`,
`closedOfSubterminal Subfunctor.finTwoBotSubterminal`, and `⊤` are pairwise distinct. -/
theorem pairwise_ne_finTwoBotSubterminal :
    List.Pairwise (· ≠ ·)
      [(⊥ : GrothendieckTopology (Fin 2)),
       openOfSubterminal Subfunctor.finTwoBotSubterminal,
       closedOfSubterminal Subfunctor.finTwoBotSubterminal,
       (⊤ : GrothendieckTopology (Fin 2))] := by
  have hS_ne_top : Sieve.finTwoBotArrowSieve ≠ (⊤ : Sieve (1 : Fin 2)) :=
    (lt_of_le_of_lt le_sup_left Sieve.finTwoBotArrowSieve_sup_compl_lt_top).ne
  have hS_mem_open : Sieve.finTwoBotArrowSieve ∈
      openOfSubterminal Subfunctor.finTwoBotSubterminal (1 : Fin 2) := by
    simp only [mem_openOfSubterminal_iff, Subfunctor.subterminalSieve_finTwoBotSubterminal_one,
      le_rfl]
  have hbot_mem_closed : (⊥ : Sieve (0 : Fin 2)) ∈
      closedOfSubterminal Subfunctor.finTwoBotSubterminal (0 : Fin 2) := by
    simp only [mem_closedOfSubterminal_iff,
      Subfunctor.subterminalSieve_finTwoBotSubterminal_zero, top_sup_eq]
  have hbot_not_open : (⊥ : Sieve (0 : Fin 2)) ∉
      openOfSubterminal Subfunctor.finTwoBotSubterminal (0 : Fin 2) := by
    simp only [mem_openOfSubterminal_iff, Subfunctor.subterminalSieve_finTwoBotSubterminal_zero,
      top_le_iff, bot_ne_top, not_false_eq_true]
  have hS_not_closed : Sieve.finTwoBotArrowSieve ∉
      closedOfSubterminal Subfunctor.finTwoBotSubterminal (1 : Fin 2) := by
    simp only [mem_closedOfSubterminal_iff, Subfunctor.subterminalSieve_finTwoBotSubterminal_one,
      sup_idem, hS_ne_top, not_false_eq_true]
  have h_bot_ne_open :
      (⊥ : GrothendieckTopology (Fin 2)) ≠ openOfSubterminal Subfunctor.finTwoBotSubterminal :=
    fun h ↦ hS_ne_top (bot_covering.1 (h ▸ hS_mem_open))
  have h_bot_ne_closed :
      (⊥ : GrothendieckTopology (Fin 2)) ≠ closedOfSubterminal Subfunctor.finTwoBotSubterminal :=
    fun h ↦ bot_ne_top (bot_covering.1 (h ▸ hbot_mem_closed))
  have h_bot_ne_top : (⊥ : GrothendieckTopology (Fin 2)) ≠ ⊤ :=
    (bot_lt_top_iff_nonempty.2 inferInstance).ne
  have h_open_ne_closed :
      openOfSubterminal Subfunctor.finTwoBotSubterminal ≠
        closedOfSubterminal Subfunctor.finTwoBotSubterminal :=
    fun h ↦ hbot_not_open (h ▸ hbot_mem_closed)
  have h_open_ne_top : openOfSubterminal Subfunctor.finTwoBotSubterminal ≠ ⊤ :=
    fun h ↦ hbot_not_open (h.symm ▸ top_covering)
  have h_closed_ne_top : closedOfSubterminal Subfunctor.finTwoBotSubterminal ≠ ⊤ :=
    fun h ↦ hS_not_closed (h.symm ▸ top_covering)
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.pairwise_singleton _ _)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h_bot_ne_open, h_bot_ne_closed, h_bot_ne_top⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h_open_ne_closed, h_open_ne_top⟩
  · simpa only [List.mem_singleton, forall_eq] using h_closed_ne_top

end GrothendieckTopology

end FinTwoOpenClosedWitness

end PaperLib.CategoryTheory
