/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import PaperLib.CategoryTheory.Functor.GradedObject.Single
public import TauCeti.CategoryTheory.GradedObject.FiniteSupport

import Mathlib.Algebra.Category.ModuleCat.Projective
import PaperLib.LinearAlgebra.Projective.DualBasis

/-!
# Finite-Support Biproduct Decompositions and Componentwise Projectivity in `GradedObject`

Building on the single-degree and cosingle-degree evaluation adjunctions from
`PaperLib.CategoryTheory.Functor.GradedObject.Single`, this module establishes:

1. **Finite-support biproduct decomposition (`hasFiniteBiproducts`, `biproductSingleIso`)**:
   in a preadditive category `C` with finite biproducts, `GradedObject J C` admits finite
   biproducts computed pointwise (`hasFiniteBiproducts`), and every graded object `X` vanishing
   outside `s : Finset J` decomposes canonically as
   `⨁ i : s, (single (i : J)).obj (X i) ≅ X` (`biproductSingleIso`), characterizing
   `X.HasFiniteSupport` up to isomorphism (`hasFiniteSupport_iff_exists_biproduct_single_iso`).
2. **Componentwise monomorphisms, epimorphisms, projectivity, and injectivity**:
   componentwise characterizations of `Mono`, `Epi`, `Projective`, and `Injective` in
   `GradedObject J C` (`mono_iff_forall_mono`, `epi_iff_forall_epi`, `projective_single_iff`,
   `injective_cosingle_iff`, `injective_single_iff`, `projective_iff_forall_projective`,
   `injective_iff_forall_injective`), together with concrete positive and negative witnesses in
   `GradedObject ℤ (ModuleCat.{0} ℤ)`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedObject.hasFiniteBiproducts`,
  `PaperLib.CategoryTheory.GradedObject.biproductSingleIso`: pointwise finite biproducts and the
  canonical finite-support biproduct decomposition into single-degree summands.
* `PaperLib.CategoryTheory.GradedObject.evalPreservesMonomorphisms`,
  `PaperLib.CategoryTheory.GradedObject.evalPreservesEpimorphisms`: preservation of monomorphisms
  and epimorphisms by degreewise evaluation functors.

## Main results

* `PaperLib.CategoryTheory.GradedObject.biproductSingleIso_hom_eq`,
  `PaperLib.CategoryTheory.GradedObject.biproductSingleIso_inv_eq`,
  `PaperLib.CategoryTheory.GradedObject.ι_biproductSingleIso_hom`,
  `PaperLib.CategoryTheory.GradedObject.biproductSingleIso_inv_π`,
  `PaperLib.CategoryTheory.GradedObject.hasFiniteSupport_iff_exists_biproduct_single_iso`:
  structural identities and finite-support characterization via finite biproducts of single-degree
  objects.
* `PaperLib.CategoryTheory.GradedObject.epi_of_epi_apply`,
  `PaperLib.CategoryTheory.GradedObject.mono_iff_forall_mono`,
  `PaperLib.CategoryTheory.GradedObject.epi_iff_forall_epi`,
  `PaperLib.CategoryTheory.GradedObject.projective_of_projective_single`,
  `PaperLib.CategoryTheory.GradedObject.projective_single_iff`,
  `PaperLib.CategoryTheory.GradedObject.injective_of_injective_cosingle`,
  `PaperLib.CategoryTheory.GradedObject.injective_cosingle_iff`,
  `PaperLib.CategoryTheory.GradedObject.injective_single_iff`,
  `PaperLib.CategoryTheory.GradedObject.projective_of_forall_projective`,
  `PaperLib.CategoryTheory.GradedObject.projective_iff_forall_projective`,
  `PaperLib.CategoryTheory.GradedObject.injective_of_forall_injective`,
  `PaperLib.CategoryTheory.GradedObject.injective_iff_forall_injective`: componentwise mono/epi,
  projectivity, and injectivity characterizations.
* `PaperLib.CategoryTheory.GradedObject.projective_single_moduleCat_int`,
  `PaperLib.CategoryTheory.GradedObject.not_isZero_single_moduleCat_int`,
  `PaperLib.CategoryTheory.GradedObject.exists_projective_and_mem_essImage_single_int`,
  `PaperLib.CategoryTheory.GradedObject.not_projective_single_moduleCat_zmod_two`,
  `PaperLib.CategoryTheory.GradedObject.exists_mem_essImage_single_and_not_projective_int`,
  `PaperLib.CategoryTheory.GradedObject.exists_projective_and_not_mem_essImage_single_int`:
  nontrivial positive and negative witnesses in `GradedObject ℤ (ModuleCat.{0} ℤ)`.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Graded Ring Theory*, North-Holland Mathematical Library 28,
  Elsevier, 1982, doi:10.1016/s0924-6509(08)x7017-5.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject

namespace PaperLib.CategoryTheory.GradedObject

/-! ### Section 1: Pointwise Finite Biproducts and Finite-Support Biproduct Decomposition -/

section BiproductDecomposition

variable {J : Type*} {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

/-- Pointwise finite biproducts on `GradedObject J C` over a preadditive category `C` with finite
biproducts. -/
noncomputable scoped instance hasFiniteBiproducts : HasFiniteBiproducts (GradedObject J C) where
  out n := ⟨fun f ↦
    let b : Bicone f :=
      { pt := fun j ↦ ⨁ fun k : Fin n ↦ f k j
        π := fun k j ↦ biproduct.π (fun m : Fin n ↦ f m j) k
        ι := fun k j ↦ biproduct.ι (fun m : Fin n ↦ f m j) k
        ι_π := fun k k' ↦ by
          apply hom_ext; intro j
          by_cases h : k = k'
          · subst h; simp
          · simp [biproduct.ι_π_ne _ h, h] }
    HasBiproduct.mk
      { bicone := b
        isBilimit := isBilimitOfTotal b <| hom_ext _ _ fun j ↦ by
          change (eval j).map (∑ k : Fin n, b.π k ≫ b.ι k) = 𝟙 (b.pt j)
          rw [Functor.map_sum]
          exact biproduct.total }⟩

/-- Every graded object `X : GradedObject J C` vanishing outside a finite subset `s : Finset J`
is canonically isomorphic to the finite biproduct `⨁ i : s, (single i).obj (X i)`. -/
@[expose]
noncomputable def biproductSingleIso [DecidableEq J] (X : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) :
    (⨁ fun i : s ↦ (single (i : J)).obj (X i)) ≅ X where
  hom := biproduct.desc fun i : s ↦ (singleEvalAdjunction C (i : J)).counit.app X
  inv := biproduct.lift fun i : s ↦ (evalSingleAdjunction C (i : J)).unit.app X
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun i' ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases h : i = i'
    · subst h; rw [biproduct.ι_π_self]; exact (retractSingleEval (i : J) X).retract
    · rw [biproduct.ι_π_ne _ h]; exact hom_single_eq_zero_of_ne (Subtype.coe_ne_coe.mpr h) _
  inv_hom_id := by
    rw [biproduct.lift_desc]
    apply hom_ext; intro j
    change (eval j).map (∑ i : s,
      (evalSingleAdjunction C (i : J)).unit.app X ≫
        (singleEvalAdjunction C (i : J)).counit.app X) = 𝟙 (X j)
    rw [Functor.map_sum]
    by_cases hj : j ∈ s
    · rw [Fintype.sum_eq_single (⟨j, hj⟩ : s)]
      · simp
      · intro i hi
        have hne : j ≠ (i : J) := fun heq ↦ hi (Subtype.ext heq.symm)
        dsimp
        rw [(isZero_single_obj_apply_of_ne (i : J) (X i) hne).eq_zero_of_tgt
          (((evalSingleAdjunction C (i : J)).unit.app X) j), zero_comp]
    · exact (hs j hj).eq_of_src _ _

/-- Definitional expansion of `biproductSingleIso X s hs`. -/
theorem biproductSingleIso_def [DecidableEq J] (X : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) :
    biproductSingleIso X s hs =
      { hom := biproduct.desc fun i : s ↦ (singleEvalAdjunction C (i : J)).counit.app X
        inv := biproduct.lift fun i : s ↦ (evalSingleAdjunction C (i : J)).unit.app X
        hom_inv_id := (biproductSingleIso X s hs).hom_inv_id
        inv_hom_id := (biproductSingleIso X s hs).inv_hom_id } := rfl

/-- The forward morphism of `biproductSingleIso X s hs` is the biproduct desc of the single-eval
counits on `s`. -/
theorem biproductSingleIso_hom_eq [DecidableEq J] (X : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) :
    (biproductSingleIso X s hs).hom =
      biproduct.desc fun i : s ↦ (singleEvalAdjunction C (i : J)).counit.app X := rfl

/-- The inverse morphism of `biproductSingleIso X s hs` is the biproduct lift of the eval-single
units on `s`. -/
theorem biproductSingleIso_inv_eq [DecidableEq J] (X : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) :
    (biproductSingleIso X s hs).inv =
      biproduct.lift fun i : s ↦ (evalSingleAdjunction C (i : J)).unit.app X := rfl

/-- Composing the `i`-th biproduct inclusion with `(biproductSingleIso X s hs).hom` recovers the
degree-`i` single-eval counit at `X`. -/
@[reassoc (attr := simp)]
theorem ι_biproductSingleIso_hom [DecidableEq J] (X : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) (i : s) :
    biproduct.ι (fun i : s ↦ (single (i : J)).obj (X i)) i ≫ (biproductSingleIso X s hs).hom =
      (singleEvalAdjunction C (i : J)).counit.app X :=
  biproduct.ι_desc _ i

/-- Composing `(biproductSingleIso X s hs).inv` with the `i`-th biproduct projection recovers the
degree-`i` eval-single unit at `X`. -/
@[reassoc (attr := simp)]
theorem biproductSingleIso_inv_π [DecidableEq J] (X : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) (i : s) :
    (biproductSingleIso X s hs).inv ≫ biproduct.π (fun i : s ↦ (single (i : J)).obj (X i)) i =
      (evalSingleAdjunction C (i : J)).unit.app X :=
  biproduct.lift_π _ i

/-- Over a preadditive category with finite biproducts, a graded object has finite support if and
only if it is isomorphic to a finite biproduct of single-degree objects. -/
theorem hasFiniteSupport_iff_exists_biproduct_single_iso [DecidableEq J]
    (X : GradedObject J C) :
    X.HasFiniteSupport ↔
      ∃ (n : ℕ) (idx : Fin n → J) (obj : Fin n → C),
        Nonempty ((⨁ fun k : Fin n ↦ (single (idx k)).obj (obj k)) ≅ X) where
  mp hX := by
    obtain ⟨s, hs⟩ := (hasFiniteSupport_iff X).mp hX
    let e : Fin s.card ≃ s := s.equivFin.symm
    let g : s → GradedObject J C := fun i ↦ (single (i : J)).obj (X i)
    exact ⟨s.card, fun k ↦ e k, fun k ↦ X (e k),
      ⟨biproduct.whiskerEquiv (f := fun k ↦ g (e k)) (g := g) e (fun _ ↦ Iso.refl _) ≪≫
        biproductSingleIso X s hs⟩⟩
  mpr := by
    rintro ⟨n, idx, obj, ⟨iso⟩⟩
    let fam : Fin n → GradedObject J C := fun k ↦ (single (idx k)).obj (obj k)
    rw [← hasFiniteSupport_iff_of_iso iso, hasFiniteSupport_iff_finite]
    refine (Set.finite_iUnion fun k : Fin n ↦
      (hasFiniteSupport_iff_finite _).mp (hasFiniteSupport_single (idx k) (obj k))).subset ?_
    intro j hj
    rw [mem_support] at hj
    by_contra h
    simp only [Set.mem_iUnion, mem_support, not_exists, not_not] at h
    apply hj
    rw [IsZero.iff_id_eq_zero]
    have htot := congrArg (fun g ↦ g j) (biproduct.total (f := fam))
    rw [categoryOfGradedObjects_id] at htot
    rw [← htot]
    change (eval j).map (∑ k : Fin n, biproduct.π fam k ≫ biproduct.ι fam k) = 0
    rw [Functor.map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      dsimp
      rw [(h k).eq_zero_of_tgt (biproduct.π fam k j), zero_comp]

end BiproductDecomposition

/-! ### Section 2: Componentwise Monomorphisms, Epimorphisms, Projectivity, and Injectivity -/

section Homological

variable {J : Type*} {C : Type*} [Category* C]

/-- A morphism of graded objects whose components are epimorphisms in every degree is an
epimorphism. -/
theorem epi_of_epi_apply {X Y : GradedObject J C} (f : X ⟶ Y) (_hf : ∀ j, Epi (f j)) : Epi f :=
  ⟨fun _ _ h ↦ funext fun j ↦ (cancel_epi (f j)).1 (congr_fun h j)⟩

/-- When `C` has an initial object, a morphism `f : X ⟶ Y` in `GradedObject J C` is a
monomorphism if and only if every component `f j` is a monomorphism in `C`. -/
@[scoped grind =]
theorem mono_iff_forall_mono [HasInitial C] {X Y : GradedObject J C} (f : X ⟶ Y) :
    Mono f ↔ ∀ j, Mono (f j) where
  mp hf j := by
    classical
    refine ⟨fun {Z} g₁ g₂ hg ↦ (singleHomEquiv j Z X).symm.injective <| (cancel_mono f).mp ?_⟩
    rw [← singleHomEquiv_naturality_right_symm, ← singleHomEquiv_naturality_right_symm]
    exact congrArg (singleHomEquiv j Z Y).symm hg
  mpr := mono_of_mono_apply f

/-- When `C` has a terminal object, a morphism `f : X ⟶ Y` in `GradedObject J C` is an
epimorphism if and only if every component `f j` is an epimorphism in `C`. -/
@[scoped grind =]
theorem epi_iff_forall_epi [HasTerminal C] {X Y : GradedObject J C} (f : X ⟶ Y) :
    Epi f ↔ ∀ j, Epi (f j) where
  mp hf j := by
    classical
    refine ⟨fun {Z} g₁ g₂ hg ↦ (homCosingleEquiv j Y Z).symm.injective <| (cancel_epi f).mp ?_⟩
    rw [← homCosingleEquiv_naturality_left_symm, ← homCosingleEquiv_naturality_left_symm]
    exact congrArg (homCosingleEquiv j X Z).symm hg
  mpr := epi_of_epi_apply f

/-- Evaluation at degree `j` preserves monomorphisms whenever `C` has an initial object. -/
scoped instance evalPreservesMonomorphisms [HasInitial C] (j : J) :
    (eval (C := C) j).PreservesMonomorphisms where
  preserves f hf := (mono_iff_forall_mono f).mp hf j

/-- Evaluation at degree `j` preserves epimorphisms whenever `C` has a terminal object. -/
scoped instance evalPreservesEpimorphisms [HasTerminal C] (j : J) :
    (eval (C := C) j).PreservesEpimorphisms where
  preserves f hf := (epi_iff_forall_epi f).mp hf j

/-- If `(single j).obj P` is projective in `GradedObject J C`, then `P` is projective in `C`. -/
theorem projective_of_projective_single [HasInitial C] [DecidableEq J] {j : J} {P : C}
    (hP : Projective ((single j).obj P)) : Projective P :=
  (singleEvalAdjunction C j).projective_of_map_projective P hP

/-- When `C` has both an initial object and a terminal object, `(single j).obj P` is projective in
`GradedObject J C` if and only if `P` is projective in `C`. -/
@[scoped grind =]
theorem projective_single_iff [HasInitial C] [HasTerminal C] [DecidableEq J] (j : J) (P : C) :
    Projective ((single j).obj P) ↔ Projective P :=
  ⟨projective_of_projective_single, (singleEvalAdjunction C j).map_projective P⟩

/-- If `(cosingle j).obj I` is injective in `GradedObject J C`, then `I` is injective in `C`. -/
theorem injective_of_injective_cosingle [HasTerminal C] [DecidableEq J] {j : J} {I : C}
    (hI : Injective ((cosingle j).obj I)) : Injective I :=
  (evalCosingleAdjunction C j).injective_of_map_injective I hI

/-- When `C` has both an initial object and a terminal object, `(cosingle j).obj I` is injective
in `GradedObject J C` if and only if `I` is injective in `C`. -/
@[grind =]
theorem injective_cosingle_iff [HasInitial C] [HasTerminal C] [DecidableEq J] (j : J) (I : C) :
    Injective ((cosingle j).obj I) ↔ Injective I :=
  ⟨injective_of_injective_cosingle, (evalCosingleAdjunction C j).map_injective I⟩

/-- In a category with a zero object, `(single j).obj I` is injective in `GradedObject J C` if and
only if `I` is injective in `C`. -/
@[scoped grind =]
theorem injective_single_iff [HasZeroObject C] [DecidableEq J] (j : J) (I : C) :
    Injective ((single j).obj I) ↔ Injective I :=
  (Injective.iso_iff ((singleIsoCosingle C j).app I)).trans (injective_cosingle_iff j I)

/-- When `C` has a terminal object, any graded object whose components are all projective in `C`
is projective in `GradedObject J C`. -/
theorem projective_of_forall_projective [HasTerminal C] {X : GradedObject J C}
    (h : ∀ j, Projective (X j)) : Projective X := by
  refine ⟨fun {E Y} f e he ↦ ?_⟩
  have hej : ∀ j, Epi (e j) := (epi_iff_forall_epi e).mp he
  have hlift : ∀ j, ∃ g : X j ⟶ E j, g ≫ e j = f j := fun j ↦
    have : Projective (X j) := h j
    have : Epi (e j) := hej j
    Projective.factors (f j) (e j)
  choose g hg using hlift
  exact ⟨g, hom_ext _ _ hg⟩

/-- In a category with a zero object, a graded object `X : GradedObject J C` is projective if and
only if `X j` is projective in `C` for every degree `j : J`. -/
@[scoped grind =]
theorem projective_iff_forall_projective [HasZeroObject C] (X : GradedObject J C) :
    Projective X ↔ ∀ j, Projective (X j) where
  mp hX j := by
    classical
    have : Projective X := hX
    exact projective_of_projective_single (retractSingleEval j X).projective
  mpr := projective_of_forall_projective

/-- When `C` has an initial object, any graded object whose components are all injective in `C` is
injective in `GradedObject J C`. -/
theorem injective_of_forall_injective [HasInitial C] {X : GradedObject J C}
    (h : ∀ j, Injective (X j)) : Injective X := by
  refine ⟨fun {A B} g f hf ↦ ?_⟩
  have hfj : ∀ j, Mono (f j) := (mono_iff_forall_mono f).mp hf
  have hlift : ∀ j, ∃ w : B j ⟶ X j, f j ≫ w = g j := fun j ↦
    have : Injective (X j) := h j
    have : Mono (f j) := hfj j
    Injective.factors (g j) (f j)
  choose w hw using hlift
  exact ⟨w, hom_ext _ _ hw⟩

/-- In a category with a zero object, a graded object `X : GradedObject J C` is injective if and
only if `X j` is injective in `C` for every degree `j : J`. -/
@[scoped grind =]
theorem injective_iff_forall_injective [HasZeroObject C] (X : GradedObject J C) :
    Injective X ↔ ∀ j, Injective (X j) where
  mp hX j := by
    classical
    have : Injective X := hX
    exact (injective_single_iff j (X j)).mp (retractSingleEval j X).injective
  mpr := injective_of_forall_injective

end Homological

/-! ### Section 3: Concrete Nontrivial Witnesses in `GradedObject ℤ (ModuleCat.{0} ℤ)` -/

section Witnesses

/-- Positive witness: `(single (0 : ℤ)).obj (ModuleCat.of ℤ ℤ)` is projective in
`GradedObject ℤ (ModuleCat.{0} ℤ)`. -/
theorem projective_single_moduleCat_int :
    Projective ((single (0 : ℤ)).obj (ModuleCat.of ℤ ℤ)) :=
  (projective_single_iff (0 : ℤ) (ModuleCat.of ℤ ℤ)).mpr inferInstance

/-- `(single (0 : ℤ)).obj (ModuleCat.of ℤ ℤ)` is not a zero object in
`GradedObject ℤ (ModuleCat.{0} ℤ)`. -/
theorem not_isZero_single_moduleCat_int :
    ¬ IsZero ((single (0 : ℤ)).obj (ModuleCat.of ℤ ℤ)) := by
  intro h
  have h0 : IsZero (ModuleCat.of ℤ ℤ) :=
    ((eval (0 : ℤ)).map_isZero h).of_iso (singleObjApplyIso (0 : ℤ) (ModuleCat.of ℤ ℤ)).symm
  exact not_subsingleton ℤ (ModuleCat.isZero_of_iff_subsingleton.mp h0)

/-- Combined nontrivial positive witness: there exists a nonzero object of
`GradedObject ℤ (ModuleCat.{0} ℤ)` that is both projective and concentrated in degree `0`. -/
theorem exists_projective_and_mem_essImage_single_int :
    ∃ X : GradedObject ℤ (ModuleCat.{0} ℤ),
      ¬ IsZero X ∧ Projective X ∧ (single (0 : ℤ)).essImage X :=
  ⟨(single (0 : ℤ)).obj (ModuleCat.of ℤ ℤ), not_isZero_single_moduleCat_int,
    projective_single_moduleCat_int,
    (single (0 : ℤ)).obj_mem_essImage (ModuleCat.of ℤ ℤ)⟩

/-- Negative witness 1: `(single (0 : ℤ)).obj (ModuleCat.of ℤ (ZMod 2))` is concentrated in
degree `0` yet is not projective in `GradedObject ℤ (ModuleCat.{0} ℤ)`. -/
theorem not_projective_single_moduleCat_zmod_two :
    ¬ Projective ((single (0 : ℤ)).obj (ModuleCat.of ℤ (ZMod 2))) := by
  rw [projective_single_iff]
  exact fun h ↦ Module.ProjectiveDualBasis.not_projective_int_zmod_two
    ((IsProjective.iff_projective (ZMod 2)).mpr h)

/-- Combined negative witness 1: an object in `(single (0 : ℤ)).essImage` need not be projective
in `GradedObject ℤ (ModuleCat.{0} ℤ)`. -/
theorem exists_mem_essImage_single_and_not_projective_int :
    ∃ X : GradedObject ℤ (ModuleCat.{0} ℤ), (single (0 : ℤ)).essImage X ∧ ¬ Projective X :=
  ⟨(single (0 : ℤ)).obj (ModuleCat.of ℤ (ZMod 2)),
    (single (0 : ℤ)).obj_mem_essImage (ModuleCat.of ℤ (ZMod 2)),
    not_projective_single_moduleCat_zmod_two⟩

/-- Negative witness 2: a projective object in `GradedObject ℤ (ModuleCat.{0} ℤ)` need not lie in
`(single (0 : ℤ)).essImage` (witnessed by the constant graded module `fun _ ↦ ModuleCat.of ℤ ℤ`). -/
theorem exists_projective_and_not_mem_essImage_single_int :
    ∃ X : GradedObject ℤ (ModuleCat.{0} ℤ), Projective X ∧ ¬ (single (0 : ℤ)).essImage X := by
  refine ⟨fun _ ↦ ModuleCat.of ℤ ℤ,
    projective_of_forall_projective fun _ ↦
      inferInstanceAs (Projective (ModuleCat.of ℤ ℤ)), ?_⟩
  rw [mem_essImage_single_iff]
  intro h
  exact not_subsingleton ℤ (ModuleCat.isZero_of_iff_subsingleton.mp (h 1 one_ne_zero))

end Witnesses

end PaperLib.CategoryTheory.GradedObject
