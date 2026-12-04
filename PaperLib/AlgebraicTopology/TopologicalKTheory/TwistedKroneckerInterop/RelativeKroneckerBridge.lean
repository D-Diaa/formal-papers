/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Relative

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Bockstein
import TauCeti.AlgebraicTopology.Cohomology.Twisted.ConstantNaturality
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Coefficients

/-!
# Relative Twisted Cohomology, Direct Cochains, and Singular Kronecker Duality Bridge

This module unifies absolute and relative singular cohomology with local coefficients
(`TauCeti.LocalCoefficientSystem.twistedCochainComplex`,
`TauCeti.LocalCoefficientSystem.twistedCohomology`, `TopPair.twistedCochainComplex`,
`TopPair.twistedCohomology`), direct local-coefficient singular cochains
(`TauCeti.LocalCoefficientSystem.cochains`, `TauCeti.LocalCoefficientSystem.cochainsEval`,
`TauCeti.LocalCoefficientSystem.cochainComplex`), and relative singular Kronecker universal
coefficient duality (`TopPair.singularKroneckerEquiv`, `TopPair.singularExtToCohomology`,
`TopPair.singularKroneckerSection`, `TopPair.singularKroneckerZeroEquiv`) under standard Lean
axioms.

## Main declarations

* `AlgebraicTopology.TwistedKroneckerInterop.relativeEmpty_twistedCohomologyIso`: empty-subspace
  reduction `P.twistedCohomology L k M n ≅ L.twistedCohomology k M n` when `IsEmpty P.snd`, with
  coefficient naturality and constant-system compatibility.
* `AlgebraicTopology.TwistedKroneckerInterop.relativeTwistedCohomologyCoefficientIso`,
  `AlgebraicTopology.TwistedKroneckerInterop.relativeTwistedCohomologyValueδ`
  (`relativeTwistedCohomologyValueδ_def`),
  `AlgebraicTopology.TwistedKroneckerInterop.relativeTwistedCohomologyCoeffδ`
  (`relativeTwistedCohomologyCoeffδ_def`): contravariant
  relative coefficient isomorphisms, relative twisted Bockstein connecting homomorphisms for
  projective-fibre local systems, and contravariant local-system connecting homomorphisms for
  injective value modules.
* `AlgebraicTopology.TwistedKroneckerInterop.directCochainsEval_coboundary_simp`: explicit
  splitting of direct local-coefficient cochain coboundary evaluation into the parallel-transported
  zeroth face and the alternating sum of initial-vertex-preserving higher faces.
* `AlgebraicTopology.TwistedKroneckerInterop.twistedKronecker`,
  `AlgebraicTopology.TwistedKroneckerInterop.relativeTwistedKronecker`,
  `AlgebraicTopology.TwistedKroneckerInterop.constantCoeff_kroneckerPairing_compat`: absolute and
  relative twisted Kronecker evaluation pairings and constant-system compatibility with
  `TopPair.singularKronecker`.
* `AlgebraicTopology.TwistedKroneckerInterop.singularKronecker_extExactSequence`,
  `AlgebraicTopology.TwistedKroneckerInterop.constantTwisted_singularKronecker_extExactSequence`:
  the split relative singular universal-coefficient short exact sequence and its transport to
  constant-coefficient relative twisted cohomology.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite TauCeti
open scoped Simplicial

universe u v w

namespace AlgebraicTopology.TwistedKroneckerInterop

/-! ### Section 1: Empty-Subspace Reduction for Relative Twisted Cohomology -/

section EmptySubspace

variable {R : Type u} [Ring R]

/-- Every singular simplex type of an empty topological space is empty. -/
theorem isEmpty_toSSet_of_isEmpty (X : TopCat.{v}) [IsEmpty X] (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj X) _⦋n⦌) :=
  ⟨fun σ ↦ isEmptyElim ((LocalCoefficientSystem.initialVertex σ).as)⟩

/-- On an empty topological space, every twisted singular chain group vanishes. -/
theorem isZero_twistedChainComplex_X_of_isEmpty {X : TopCat.{v}} [IsEmpty X]
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (n : ℕ) :
    IsZero (L.twistedChainComplex.X n) := by
  have : IsEmpty ((TopCat.toSSet.obj X) _⦋n⦌) := isEmpty_toSSet_of_isEmpty X n
  rw [IsZero.iff_id_eq_zero]
  apply LocalCoefficientSystem.twistedChainComplex_hom_ext; intro σ; exact isEmptyElim σ

/-- On an empty topological space, the twisted singular chain complex is a zero object. -/
theorem isZero_twistedChainComplex_of_isEmpty {X : TopCat.{v}} [IsEmpty X]
    (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    IsZero L.twistedChainComplex := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext; intro n
  exact (isZero_twistedChainComplex_X_of_isEmpty L n).eq_of_src _ _

/-- On an empty topological space, the twisted cochain complex vanishes in every degree. -/
theorem isZero_twistedCochainComplex_of_isEmpty {X : TopCat.{v}} [IsEmpty X]
    (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R) :
    IsZero (L.twistedCochainComplex k M) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext; intro n; apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
  exact (isZero_twistedChainComplex_X_of_isEmpty L n).eq_of_src _ _

/-- On an empty topological space, every twisted cohomology group vanishes. -/
theorem isZero_twistedCohomology_of_isEmpty {X : TopCat.{v}} [IsEmpty X]
    (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    IsZero (L.twistedCohomology k M n) :=
  (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (isZero_twistedCochainComplex_of_isEmpty L k M)

/-- For a topological pair `(X, A)` with `A` empty, `TopPair.twistedChainComplexπ` is an
isomorphism. -/
theorem isIso_twistedChainComplexπ_of_isEmpty (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    IsIso (P.twistedChainComplexπ L) := by
  have hz := isZero_twistedChainComplex_of_isEmpty (P.subspaceSystem L)
  have hzero : LocalCoefficientSystem.twistedChainComplexMap P.map L = 0 := hz.eq_of_src _ _
  have hS := P.shortExact_twistedChainComplexShortComplex L
  have : Mono (P.twistedChainComplexπ L) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} α hα ↦ ?_
    have h0 : hS.exact.lift α hα = 0 := hz.eq_of_tgt _ _
    simpa [h0, hzero] using (hS.exact.lift_f α hα).symm
  exact isIso_of_mono_of_epi (P.twistedChainComplexπ L)

/-- Canonical isomorphism `L.twistedChainComplex ≅ P.twistedChainComplex L` when `IsEmpty P.snd`. -/
def relativeEmptyTwistedChainComplexIso (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    L.twistedChainComplex ≅ P.twistedChainComplex L :=
  @asIso _ _ _ _ (P.twistedChainComplexπ L) (isIso_twistedChainComplexπ_of_isEmpty P L)

theorem relativeEmptyTwistedChainComplexIso_def (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    relativeEmptyTwistedChainComplexIso P L =
      @asIso _ _ _ _ (P.twistedChainComplexπ L) (isIso_twistedChainComplexπ_of_isEmpty P L) := by
  rfl

@[simp]
theorem relativeEmptyTwistedChainComplexIso_hom (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    (relativeEmptyTwistedChainComplexIso P L).hom = P.twistedChainComplexπ L := by rfl

/-- For a pair `(X, A)` with `A` empty, `(P.twistedCochainComplexShortComplex L k M).f` is an
isomorphism. -/
theorem isIso_twistedCochainComplexShortComplex_f_of_isEmpty (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R) :
    IsIso (P.twistedCochainComplexShortComplex L k M).f := by
  have : IsIso (P.twistedChainComplexπ L) := isIso_twistedChainComplexπ_of_isEmpty P L
  rw [TopPair.twistedCochainComplexShortComplex_f_eq]
  exact Functor.map_isIso _ _

/-- For a pair `(X, A)` with `A` empty, `P.twistedCohomologyπ L k M n` is an isomorphism in every
degree `n`. -/
theorem isIso_twistedCohomologyπ_of_isEmpty (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    IsIso (P.twistedCohomologyπ L k M n) := by
  have : IsIso (P.twistedCochainComplexShortComplex L k M).f :=
    isIso_twistedCochainComplexShortComplex_f_of_isEmpty P L k M
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isIso _

/-- Canonical isomorphism `P.twistedCochainComplex L k M ≅ L.twistedCochainComplex k M` when
`IsEmpty P.snd`. -/
def relativeEmptyTwistedCochainComplexIso (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R) :
    P.twistedCochainComplex L k M ≅ L.twistedCochainComplex k M :=
  @asIso _ _ _ _ (P.twistedCochainComplexShortComplex L k M).f
    (isIso_twistedCochainComplexShortComplex_f_of_isEmpty P L k M)

theorem relativeEmptyTwistedCochainComplexIso_def (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R) :
    relativeEmptyTwistedCochainComplexIso P L k M =
      @asIso _ _ _ _ (P.twistedCochainComplexShortComplex L k M).f
        (isIso_twistedCochainComplexShortComplex_f_of_isEmpty P L k M) := by rfl

@[simp]
theorem relativeEmptyTwistedCochainComplexIso_hom (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R) :
    (relativeEmptyTwistedCochainComplexIso P L k M).hom =
      (P.twistedCochainComplexShortComplex L k M).f := by rfl

/-- **Empty-subspace reduction for relative twisted cohomology**: for any topological pair `P`
with `IsEmpty P.snd` and any local coefficient system `L` on `P.fst`, `P.twistedCohomologyπ` is an
isomorphism `P.twistedCohomology L k M n ≅ L.twistedCohomology k M n`. -/
@[nolint defsWithUnderscore]
def relativeEmpty_twistedCohomologyIso (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    P.twistedCohomology L k M n ≅ L.twistedCohomology k M n :=
  @asIso _ _ _ _ (P.twistedCohomologyπ L k M n)
    (isIso_twistedCohomologyπ_of_isEmpty P L k M n)

theorem relativeEmpty_twistedCohomologyIso_def (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    relativeEmpty_twistedCohomologyIso P L k M n =
      @asIso _ _ _ _ (P.twistedCohomologyπ L k M n)
        (isIso_twistedCohomologyπ_of_isEmpty P L k M n) := by rfl

@[simp]
theorem relativeEmpty_twistedCohomologyIso_hom (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    (relativeEmpty_twistedCohomologyIso P L k M n).hom = P.twistedCohomologyπ L k M n := by rfl

@[reassoc]
theorem relativeEmpty_twistedCohomologyIso_hom_naturality_coefficient (P : TopPair.{v})
    [IsEmpty P.snd] {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    (relativeEmpty_twistedCohomologyIso P K k M n).hom ≫
        LocalCoefficientSystem.twistedCohomologyCoefficientMap k M η n =
      P.twistedCohomologyCoefficientMap k M η n ≫
        (relativeEmpty_twistedCohomologyIso P L k M n).hom :=
  P.twistedCohomologyπ_naturality_coefficient k M η n

/-- For a constant local system on a pair with empty subspace, `relativeEmpty_twistedCohomologyIso`
commutes with the constant-system untwisting isomorphisms and `TopPair.singularCohomologyπ`. -/
@[reassoc]
theorem relativeEmpty_twistedCohomologyIso_hom_constant_compat (P : TopPair.{v}) [IsEmpty P.snd]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M N : ModuleCat.{max v w} R) (n : ℕ) :
    (relativeEmpty_twistedCohomologyIso P
        ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M n).hom ≫
        (LocalCoefficientSystem.twistedCohomologyConstantIso k M P.fst N n).hom =
      (P.twistedCohomologyConstantIso k M N n).hom ≫ P.singularCohomologyπ N k M n := by
  let πs : ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{max v w} R)).obj N).obj
      P.fst ⟶ P.singularChainComplex N := P.singularChainComplexπ N
  have hπ : P.twistedChainComplexπ ((LocalCoefficientSystem.constantFunctor P.fst).obj N) ≫
      (P.twistedChainComplexConstantIso N).hom =
      (LocalCoefficientSystem.twistedChainComplexConstantIso P.fst N).hom ≫ πs :=
    P.twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom N
  have hcochain := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op) hπ
  simp only [op_comp, Functor.map_comp] at hcochain
  have hhom := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n) hcochain
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hhom
  have hinv : (P.twistedCohomologyConstantIso k M N n).inv ≫
      P.twistedCohomologyπ ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M n =
      P.singularCohomologyπ N k M n ≫
        (LocalCoefficientSystem.twistedCohomologyConstantIso k M P.fst N n).inv := by
    rw [TopPair.twistedCohomologyConstantIso_inv, TopPair.twistedCochainComplexConstantIso_inv,
      LocalCoefficientSystem.twistedCohomologyConstantIso_inv,
      LocalCoefficientSystem.twistedCochainComplexConstantIso_inv]
    exact hhom
  rw [relativeEmpty_twistedCohomologyIso_hom,
    ← Category.id_comp (P.twistedCohomologyπ _ k M n),
    ← (P.twistedCohomologyConstantIso k M N n).hom_inv_id, Category.assoc, Category.assoc,
    ← Category.assoc _ (P.twistedCohomologyπ _ k M n), hinv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- For a pair with empty subspace, the subspace twisted cohomology vanishes in every degree. -/
theorem isZero_subspace_twistedCohomology_of_isEmpty (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    IsZero ((P.subspaceSystem L).twistedCohomology k M n) :=
  isZero_twistedCohomology_of_isEmpty (P.subspaceSystem L) k M n

/-- For a pair with empty subspace, `TopPair.twistedCohomologyδ` vanishes. -/
@[simp]
theorem twistedCohomologyδ_eq_zero_of_isEmpty (P : TopPair.{v}) [IsEmpty P.snd]
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n m : ℕ) (h : n + 1 = m := by lia) :
    P.twistedCohomologyδ L k M n m h = 0 :=
  (isZero_subspace_twistedCohomology_of_isEmpty P L k M n).eq_of_src _ _

/-- Specialization of `relativeEmpty_twistedCohomologyIso` to `TopPair.ofSubset (∅ : Set X)`. -/
def relativeEmptySubsetTwistedCohomologyIso {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    (TopPair.ofSubset (∅ : Set X)).twistedCohomology L k M n ≅
      L.twistedCohomology k M n :=
  let _ : IsEmpty (TopPair.ofSubset (∅ : Set X)).snd :=
    Subtype.isEmpty_of_false fun _ ↦ Set.notMem_empty _
  relativeEmpty_twistedCohomologyIso (TopPair.ofSubset (∅ : Set X)) L k M n

theorem relativeEmptySubsetTwistedCohomologyIso_def {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    relativeEmptySubsetTwistedCohomologyIso L k M n =
      let _ : IsEmpty (TopPair.ofSubset (∅ : Set X)).snd :=
        Subtype.isEmpty_of_false fun _ ↦ Set.notMem_empty _
      relativeEmpty_twistedCohomologyIso (TopPair.ofSubset (∅ : Set X)) L k M n := by rfl

@[simp]
theorem relativeEmptySubsetTwistedCohomologyIso_hom {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    (relativeEmptySubsetTwistedCohomologyIso L k M n).hom =
      (TopPair.ofSubset (∅ : Set X)).twistedCohomologyπ L k M n := by rfl

end EmptySubspace

/-! ### Section 2: Relative Coefficient Isomorphisms and Connecting Homomorphisms -/

section RelativeCoefficients

variable {R : Type u} [Ring R]

section CoeffIso

variable (P : TopPair.{v}) (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
  (M : ModuleCat.{max v w} R)
  {L K J : LocalCoefficientSystem.{u, v, max v w} R P.fst}

/-- An isomorphism of local coefficient systems induces a contravariant isomorphism of relative
twisted cochain complexes. -/
def relativeTwistedCochainComplexCoefficientIso (e : L ≅ K) :
    P.twistedCochainComplex K k M ≅ P.twistedCochainComplex L k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).mapIso
    (P.twistedChainComplexCoefficientIso e).op

theorem relativeTwistedCochainComplexCoefficientIso_def (e : L ≅ K) :
    relativeTwistedCochainComplexCoefficientIso P k M e =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).mapIso
        (P.twistedChainComplexCoefficientIso e).op := by rfl

@[simp]
theorem relativeTwistedCochainComplexCoefficientIso_hom (e : L ≅ K) :
    (relativeTwistedCochainComplexCoefficientIso P k M e).hom =
      P.twistedCochainComplexCoefficientMap k M e.hom := by
  rw [relativeTwistedCochainComplexCoefficientIso, Functor.mapIso_hom, Iso.op_hom,
    TopPair.twistedChainComplexCoefficientIso_hom]

@[simp]
theorem relativeTwistedCochainComplexCoefficientIso_inv (e : L ≅ K) :
    (relativeTwistedCochainComplexCoefficientIso P k M e).inv =
      P.twistedCochainComplexCoefficientMap k M e.inv := by
  rw [relativeTwistedCochainComplexCoefficientIso, Functor.mapIso_inv, Iso.op_inv,
    TopPair.twistedChainComplexCoefficientIso_inv]

/-- An isomorphism of local coefficient systems induces a contravariant isomorphism on relative
twisted cohomology in every degree. -/
def relativeTwistedCohomologyCoefficientIso (e : L ≅ K) (n : ℕ) :
    P.twistedCohomology K k M n ≅ P.twistedCohomology L k M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (relativeTwistedCochainComplexCoefficientIso P k M e)

theorem relativeTwistedCohomologyCoefficientIso_def (e : L ≅ K) (n : ℕ) :
    relativeTwistedCohomologyCoefficientIso P k M e n =
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (relativeTwistedCochainComplexCoefficientIso P k M e) := by rfl

@[simp]
theorem relativeTwistedCohomologyCoefficientIso_hom (e : L ≅ K) (n : ℕ) :
    (relativeTwistedCohomologyCoefficientIso P k M e n).hom =
      P.twistedCohomologyCoefficientMap k M e.hom n := by
  rw [relativeTwistedCohomologyCoefficientIso, Functor.mapIso_hom,
    relativeTwistedCochainComplexCoefficientIso_hom, HomologicalComplex.homologyFunctor_map]

@[simp]
theorem relativeTwistedCohomologyCoefficientIso_inv (e : L ≅ K) (n : ℕ) :
    (relativeTwistedCohomologyCoefficientIso P k M e n).inv =
      P.twistedCohomologyCoefficientMap k M e.inv n := by
  rw [relativeTwistedCohomologyCoefficientIso, Functor.mapIso_inv,
    relativeTwistedCochainComplexCoefficientIso_inv, HomologicalComplex.homologyFunctor_map]

@[simp]
theorem relativeTwistedCohomologyCoefficientIso_refl
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) (n : ℕ) :
    relativeTwistedCohomologyCoefficientIso P k M (Iso.refl L) n = Iso.refl _ := by ext; simp

theorem relativeTwistedCohomologyCoefficientIso_trans (e₁ : L ≅ K) (e₂ : K ≅ J) (n : ℕ) :
    relativeTwistedCohomologyCoefficientIso P k M (e₁ ≪≫ e₂) n =
      relativeTwistedCohomologyCoefficientIso P k M e₂ n ≪≫
        relativeTwistedCohomologyCoefficientIso P k M e₁ n := by
  ext; simp [TopPair.twistedCohomologyCoefficientMap_comp]

@[reassoc]
theorem relativeTwistedCohomologyCoefficientIso_hom_comp_twistedCohomologyπ
    (e : L ≅ K) (n : ℕ) :
    (relativeTwistedCohomologyCoefficientIso P k M e n).hom ≫ P.twistedCohomologyπ L k M n =
      P.twistedCohomologyπ K k M n ≫
        (LocalCoefficientSystem.twistedCohomologyCoefficientIso k M e n).hom := by
  rw [relativeTwistedCohomologyCoefficientIso_hom,
    LocalCoefficientSystem.twistedCohomologyCoefficientIso_hom]
  exact (P.twistedCohomologyπ_naturality_coefficient k M e.hom n).symm

end CoeffIso

section ValueConnecting

variable (P : TopPair.{v}) (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)

/-- For a topological pair `P`, `(P.twistedChainComplexπ L).f n` is a split epimorphism in every
degree `n`. -/
theorem isSplitEpi_twistedChainComplexπ_f (n : ℕ) :
    IsSplitEpi ((P.twistedChainComplexπ L).f n) := by
  have hS := (P.shortExact_twistedChainComplexShortComplex L).map_of_exact
    (HomologicalComplex.eval (ModuleCat.{max v w} R) (ComplexShape.down ℕ) n)
  have : IsSplitMono ((P.twistedChainComplexShortComplex L).map
      (HomologicalComplex.eval (ModuleCat.{max v w} R) (ComplexShape.down ℕ) n)).f := by
    change IsSplitMono ((LocalCoefficientSystem.twistedChainComplexMap P.map L).f n)
    infer_instance
  let sp := ShortComplex.Splitting.ofExactOfRetraction _ hS.exact
    (retraction _) (IsSplitMono.id _) hS.epi_g
  exact ⟨⟨sp.s, sp.s_g⟩⟩

/-- When every fibre of `L` is projective, each relative twisted singular chain module
`(P.twistedChainComplex L).X n` is projective. -/
theorem projective_relativeTwistedChainComplex_X [∀ x, Projective (L.obj x)] (n : ℕ) :
    Projective ((P.twistedChainComplex L).X n) := by
  have : IsSplitEpi ((P.twistedChainComplexπ L).f n) := isSplitEpi_twistedChainComplexπ_f P L n
  refine ⟨fun {E X} f e _ ↦ ⟨section_ ((P.twistedChainComplexπ L).f n) ≫
    Projective.factorThru ((P.twistedChainComplexπ L).f n ≫ f) e, ?_⟩⟩
  rw [Category.assoc, Projective.factorThru_comp, IsSplitEpi.id_assoc]

variable (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]

/-- The short complex of relative twisted cochain complexes induced by a short complex `S` of
target value modules. -/
abbrev relativeTwistedValueShortComplex (S : ShortComplex (ModuleCat.{max v w} R)) :
    ShortComplex (CochainComplex (ModuleCat.{max v w} k) ℕ) :=
  S.map ((P.twistedChainComplex L).linearYonedaObjFunctor k)

variable [∀ x, Projective (L.obj x)] {S : ShortComplex (ModuleCat.{max v w} R)}

/-- When the fibres of `L` are projective, a short exact sequence of value modules induces a short
exact sequence of relative twisted cochain complexes. -/
theorem shortExact_relativeTwistedValueShortComplex (hS : S.ShortExact) :
    (relativeTwistedValueShortComplex P L k S).ShortExact := by
  have : ∀ n, Projective ((P.twistedChainComplex L).X n) :=
    projective_relativeTwistedChainComplex_X P L
  exact (P.twistedChainComplex L).shortExact_map_linearYonedaObjFunctor k hS

/-- The **relative twisted Bockstein connecting homomorphism**
`Hⁿ(X, A; L, S.X₃) ⟶ Hᵐ(X, A; L, S.X₁)` (for `n + 1 = m`) associated to a short exact sequence
of value modules when `L` has projective fibres. -/
def relativeTwistedCohomologyValueδ (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m := by lia) :
    P.twistedCohomology L k S.X₃ n ⟶ P.twistedCohomology L k S.X₁ m :=
  (shortExact_relativeTwistedValueShortComplex P L k hS).δ n m (by simpa)

theorem relativeTwistedCohomologyValueδ_def (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    relativeTwistedCohomologyValueδ P L k hS n m h =
      (shortExact_relativeTwistedValueShortComplex P L k hS).δ n m (by simpa) := by rfl

@[reassoc (attr := simp)]
theorem comp_relativeTwistedCohomologyValueδ (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    HomologicalComplex.homologyMap ((P.twistedChainComplex L).linearYonedaObjMap k S.g) n ≫
        relativeTwistedCohomologyValueδ P L k hS n m h = 0 :=
  (shortExact_relativeTwistedValueShortComplex P L k hS).comp_δ n m (by simpa)

@[reassoc (attr := simp)]
theorem relativeTwistedCohomologyValueδ_comp (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    relativeTwistedCohomologyValueδ P L k hS n m h ≫
        HomologicalComplex.homologyMap ((P.twistedChainComplex L).linearYonedaObjMap k S.f) m = 0 :=
  (shortExact_relativeTwistedValueShortComplex P L k hS).δ_comp n m (by simpa)

/-- Exactness at `Hᵐ(X, A; L, S.X₁)` in the relative twisted value-coefficient sequence. -/
theorem relativeTwistedCohomology_exact_value₁ (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (relativeTwistedCohomologyValueδ_comp P L k hS n m h)).Exact :=
  (shortExact_relativeTwistedValueShortComplex P L k hS).homology_exact₁ n m (by simpa)

/-- Exactness at `Hⁿ(X, A; L, S.X₂)` in the relative twisted value-coefficient sequence. -/
theorem relativeTwistedCohomology_exact_value₂ (hS : S.ShortExact) (n : ℕ) :
    ((relativeTwistedValueShortComplex P L k S).map
      (HomologicalComplex.homologyFunctor _ _ n)).Exact :=
  (shortExact_relativeTwistedValueShortComplex P L k hS).homology_exact₂ n

/-- Exactness at `Hⁿ(X, A; L, S.X₃)` in the relative twisted value-coefficient sequence. -/
theorem relativeTwistedCohomology_exact_value₃ (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (comp_relativeTwistedCohomologyValueδ P L k hS n m h)).Exact :=
  (shortExact_relativeTwistedValueShortComplex P L k hS).homology_exact₃ n m (by simpa)

/-- The relative twisted Bockstein homomorphism commutes with `TopPair.twistedCohomologyπ` and the
absolute twisted value-coefficient connecting homomorphism. -/
@[reassoc]
theorem relativeTwistedCohomologyValueδ_comp_twistedCohomologyπ (hS : S.ShortExact)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    relativeTwistedCohomologyValueδ P L k hS n m h ≫ P.twistedCohomologyπ L k S.X₁ m =
      P.twistedCohomologyπ L k S.X₃ n ≫
        (L.twistedChainComplex.shortExact_map_linearYonedaObjFunctor k hS).δ n m (by simpa) := by
  let ψ : relativeTwistedValueShortComplex P L k S ⟶
      S.map (L.twistedChainComplex.linearYonedaObjFunctor k) :=
    ShortComplex.homMk (P.twistedCochainComplexShortComplex L k S.X₁).f
      (P.twistedCochainComplexShortComplex L k S.X₂).f
      (P.twistedCochainComplexShortComplex L k S.X₃).f
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
        (P.twistedChainComplexπ L) S.f).symm
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
        (P.twistedChainComplexπ L) S.g).symm
  exact HomologicalComplex.HomologySequence.δ_naturality ψ
    (shortExact_relativeTwistedValueShortComplex P L k hS)
    (L.twistedChainComplex.shortExact_map_linearYonedaObjFunctor k hS) n m (by simpa)

end ValueConnecting

section LocalSystemConnecting

variable (P : TopPair.{v}) (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)]
  (M : ModuleCat.{max v w} R)

/-- The short complex of relative twisted chain complexes induced by a short complex `S` of local
coefficient systems on `P.fst`. -/
abbrev relativeTwistedChainCoeffShortComplex
    (S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)) :
    ShortComplex (ChainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk
    (P.twistedChainComplexCoefficientMap S.f)
    (P.twistedChainComplexCoefficientMap S.g)
    (by
      rw [← TopPair.twistedChainComplexCoefficientMap_comp, S.zero]
      apply (cancel_epi (P.twistedChainComplexπ S.X₁)).1
      rw [TopPair.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap, comp_zero]
      apply HomologicalComplex.hom_ext; intro n
      apply LocalCoefficientSystem.twistedChainComplex_hom_ext; intro σ
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, comp_zero,
        LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc]
      simp)

/-- The short complex of relative twisted cochain complexes (contravariant in the local system)
induced by a short complex `S` of local coefficient systems on `P.fst`. -/
abbrev relativeTwistedCoeffShortComplex
    (S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)) :
    ShortComplex (CochainComplex (ModuleCat.{max v w} k) ℕ) :=
  (relativeTwistedChainCoeffShortComplex P S).op.map (TauCeti.ChainComplex.linearYonedaFunctor k M)

private theorem twistedChainComplexCoeff_twistedChainComplexCoefficientMap_f
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K) (n : ℕ)
    (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌)
    (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map)
    (y : (P.twistedChainComplex L).X n) :
    (P.twistedChainComplexCoeff K σ hσ).hom (((P.twistedChainComplexCoefficientMap η).f n).hom y) =
      (η.app (LocalCoefficientSystem.initialVertex σ)).hom
        ((P.twistedChainComplexCoeff L σ hσ).hom y) := by
  obtain ⟨a, rfl⟩ := P.twistedChainComplexπ_f_surjective L y
  have hcomm : ((P.twistedChainComplexCoefficientMap η).f n).hom
      (((P.twistedChainComplexπ L).f n).hom a) = ((P.twistedChainComplexπ K).f n).hom
        (((LocalCoefficientSystem.twistedChainComplexCoefficientMap η).f n).hom a) := by
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun φ ↦ (φ.f n).hom a)
        (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap η)
  rw [hcomm, TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply,
    TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply]
  have hcomp : (LocalCoefficientSystem.twistedChainComplexCoefficientMap η).f n ≫
      LocalCoefficientSystem.twistedChainComplexCoeff K σ =
      LocalCoefficientSystem.twistedChainComplexCoeff L σ ≫
        η.app (LocalCoefficientSystem.initialVertex σ) := by
    apply LocalCoefficientSystem.twistedChainComplex_hom_ext; intro τ
    rw [LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc]
    by_cases hτ : τ = σ
    · subst hτ; simp
    · simp [LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoeff_of_ne,
        LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoeff_of_ne_assoc, hτ]
  exact congrArg (fun φ ↦ φ.hom a) hcomp

private theorem coeff_finset_sum_ι {L : LocalCoefficientSystem.{u, v, max v w} R P.fst} {n : ℕ}
    [DecidableEq ((TopCat.toSSet.obj P.fst) _⦋n⦌)]
    (s : Finset ((TopCat.toSSet.obj P.fst) _⦋n⦌))
    (c : ∀ σ, L.obj (LocalCoefficientSystem.initialVertex σ))
    (ρ : (TopCat.toSSet.obj P.fst) _⦋n⦌) :
    (LocalCoefficientSystem.twistedChainComplexCoeff L ρ).hom
        (∑ σ ∈ s, (LocalCoefficientSystem.ιTwistedChainComplex L n σ).hom (c σ)) =
      if ρ ∈ s then c ρ else 0 := by
  rw [map_sum]
  have hne_zero (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌) (hne : σ ≠ ρ) :
      (LocalCoefficientSystem.twistedChainComplexCoeff L ρ).hom
        ((LocalCoefficientSystem.ιTwistedChainComplex L n σ).hom (c σ)) = 0 := by
    have := congrArg (fun φ ↦ φ.hom (c σ))
      (LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoeff_of_ne L hne)
    simpa using this
  by_cases hmem : ρ ∈ s
  · simp only [hmem, ↓reduceIte]; rw [Finset.sum_eq_single ρ]
    · have := congrArg (fun φ ↦ φ.hom (c ρ))
        (LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoeff L ρ)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
        using this
    · exact fun σ _ hne ↦ hne_zero σ hne
    · exact fun hnot ↦ (hnot hmem).elim
  · simp only [hmem, ↓reduceIte]
    exact Finset.sum_eq_zero fun σ hσ ↦ hne_zero σ fun heq ↦ hmem (heq ▸ hσ)

/-- A short exact sequence of local coefficient systems on `P.fst` induces a short exact sequence
of relative twisted chain complexes. -/
theorem shortExact_relativeTwistedChainCoeffShortComplex
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact) :
    (relativeTwistedChainCoeffShortComplex P S).ShortExact := by
  classical
  apply HomologicalComplex.shortExact_of_degreewise_shortExact; intro n
  have hfib (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌) :=
    hS.map_of_exact ((evaluation (FundamentalGroupoid P.fst) (ModuleCat.{max v w} R)).obj
      (LocalCoefficientSystem.initialVertex σ))
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).2; intro y hy
    obtain ⟨a, rfl⟩ := P.twistedChainComplexπ_f_surjective S.X₂ y
    have hcoeff (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌)
        (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
        (S.g.app (LocalCoefficientSystem.initialVertex σ)).hom
          ((LocalCoefficientSystem.twistedChainComplexCoeff S.X₂ σ).hom a) = 0 := by
      have h0 := congrArg (fun z ↦ (P.twistedChainComplexCoeff S.X₃ σ hσ).hom z) hy
      simp only [relativeTwistedChainCoeffShortComplex, ShortComplex.map_g,
        HomologicalComplex.eval_map, map_zero] at h0
      rwa [twistedChainComplexCoeff_twistedChainComplexCoefficientMap_f,
        TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply] at h0
    have hlift (σ) (hσ) := (ShortComplex.moduleCat_exact_iff _).1 (hfib σ).exact _ (hcoeff σ hσ)
    let supp := (LocalCoefficientSystem.finite_support_twistedChainComplexCoeff S.X₂ a).toFinset
    let c : ∀ σ, S.X₁.obj (LocalCoefficientSystem.initialVertex σ) := fun σ ↦
      if hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map then (hlift σ hσ).choose else 0
    refine ⟨((P.twistedChainComplexπ S.X₁).f n).hom
      (∑ σ ∈ supp, (LocalCoefficientSystem.ιTwistedChainComplex S.X₁ n σ).hom (c σ)), ?_⟩
    apply P.twistedChainComplex_ext_coeff S.X₂; intro ρ hρ
    simp only [relativeTwistedChainCoeffShortComplex, ShortComplex.map_f,
      HomologicalComplex.eval_map]
    rw [twistedChainComplexCoeff_twistedChainComplexCoefficientMap_f,
      TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply,
      TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply, coeff_finset_sum_ι]
    by_cases hmem : ρ ∈ supp
    · simp only [hmem, ↓reduceIte, c, hρ]; exact (hlift ρ hρ).choose_spec
    · simp only [hmem, ↓reduceIte, map_zero]
      exact (not_ne_iff.1 fun hne ↦ hmem (by simpa [supp] using hne)).symm
  · apply (ModuleCat.mono_iff_injective _).2; intro y₁ y₂ heq
    apply P.twistedChainComplex_ext_coeff S.X₁; intro σ hσ; apply (hfib σ).moduleCat_injective_f
    have h := congrArg (fun z ↦ (P.twistedChainComplexCoeff S.X₂ σ hσ).hom z) heq
    change (P.twistedChainComplexCoeff S.X₂ σ hσ).hom
        (((P.twistedChainComplexCoefficientMap S.f).f n).hom y₁) =
      (P.twistedChainComplexCoeff S.X₂ σ hσ).hom
        (((P.twistedChainComplexCoefficientMap S.f).f n).hom y₂) at h
    rwa [twistedChainComplexCoeff_twistedChainComplexCoefficientMap_f,
      twistedChainComplexCoeff_twistedChainComplexCoefficientMap_f] at h
  · apply (ModuleCat.epi_iff_surjective _).2; intro y
    obtain ⟨a, rfl⟩ := P.twistedChainComplexπ_f_surjective S.X₃ y
    have hsurj (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌) := (hfib σ).moduleCat_surjective_g
      ((LocalCoefficientSystem.twistedChainComplexCoeff S.X₃ σ).hom a)
    let supp := (LocalCoefficientSystem.finite_support_twistedChainComplexCoeff S.X₃ a).toFinset
    refine ⟨((P.twistedChainComplexπ S.X₂).f n).hom
      (∑ σ ∈ supp, (LocalCoefficientSystem.ιTwistedChainComplex S.X₂ n σ).hom
        (hsurj σ).choose), ?_⟩
    apply P.twistedChainComplex_ext_coeff S.X₃; intro ρ hρ
    simp only [relativeTwistedChainCoeffShortComplex, ShortComplex.map_g,
      HomologicalComplex.eval_map]
    rw [twistedChainComplexCoeff_twistedChainComplexCoefficientMap_f,
      TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply,
      TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply, coeff_finset_sum_ι]
    by_cases hmem : ρ ∈ supp
    · simp only [hmem, ↓reduceIte]; exact (hsurj ρ).choose_spec
    · simp only [hmem, ↓reduceIte, map_zero]
      exact (not_ne_iff.1 fun hne ↦ hmem (by simpa [supp] using hne)).symm

/-- When the target value module `M` is injective, a short exact sequence of local coefficient
systems on `P.fst` induces a short exact sequence of relative twisted cochain complexes. -/
theorem shortExact_relativeTwistedCoeffShortComplex [Injective M]
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact) :
    (relativeTwistedCoeffShortComplex P k M S).ShortExact := by
  have hchain := shortExact_relativeTwistedChainCoeffShortComplex P hS
  apply HomologicalComplex.shortExact_of_degreewise_shortExact; intro n
  let ev := HomologicalComplex.eval (ModuleCat.{max v w} R) (ComplexShape.down ℕ) n
  have hdeg := hchain.map_of_exact ev
  have := hdeg.mono_f; have := hdeg.epi_g
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (ShortComplex.moduleCat_exact_iff _).2 fun φ hφ ↦
      ⟨hdeg.exact.desc φ hφ, hdeg.exact.g_desc φ hφ⟩
  · exact (ModuleCat.mono_iff_injective _).2 fun _ _ hφ ↦
      (cancel_epi ((relativeTwistedChainCoeffShortComplex P S).map ev).g).1 hφ
  · exact (ModuleCat.epi_iff_surjective _).2 fun φ ↦
      @Injective.factors (ModuleCat.{max v w} R) _ M _ _ _ φ
        ((relativeTwistedChainCoeffShortComplex P S).map ev).f hdeg.mono_f

/-- The **contravariant local-system connecting homomorphism**
`Hⁿ(X, A; S.X₁, M) ⟶ Hᵐ(X, A; S.X₃, M)` (for `n + 1 = m`) associated to a short exact sequence
`0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` of local coefficient systems and an injective value module `M`. -/
def relativeTwistedCohomologyCoeffδ [Injective M]
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    P.twistedCohomology S.X₁ k M n ⟶ P.twistedCohomology S.X₃ k M m :=
  (shortExact_relativeTwistedCoeffShortComplex P k M hS).δ n m (by simpa)

theorem relativeTwistedCohomologyCoeffδ_def [Injective M]
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    relativeTwistedCohomologyCoeffδ P k M hS n m h =
      (shortExact_relativeTwistedCoeffShortComplex P k M hS).δ n m (by simpa) := by rfl

@[reassoc (attr := simp)]
theorem comp_relativeTwistedCohomologyCoeffδ [Injective M]
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    P.twistedCohomologyCoefficientMap k M S.f n ≫
        relativeTwistedCohomologyCoeffδ P k M hS n m h = 0 :=
  (shortExact_relativeTwistedCoeffShortComplex P k M hS).comp_δ n m (by simpa)

@[reassoc (attr := simp)]
theorem relativeTwistedCohomologyCoeffδ_comp [Injective M]
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    relativeTwistedCohomologyCoeffδ P k M hS n m h ≫
        P.twistedCohomologyCoefficientMap k M S.g m = 0 :=
  (shortExact_relativeTwistedCoeffShortComplex P k M hS).δ_comp n m (by simpa)

/-- Exactness at `Hᵐ(X, A; S.X₃, M)` in the relative local-system coefficient long exact
sequence. -/
theorem relativeTwistedCohomology_exact_coeff₁ [Injective M]
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (relativeTwistedCohomologyCoeffδ_comp P k M hS n m h)).Exact :=
  (shortExact_relativeTwistedCoeffShortComplex P k M hS).homology_exact₁ n m (by simpa)

/-- Exactness at `Hⁿ(X, A; S.X₂, M)` in the relative local-system coefficient long exact
sequence. -/
theorem relativeTwistedCohomology_exact_coeff₂ [Injective M]
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact)
    (n : ℕ) :
    ((relativeTwistedCoeffShortComplex P k M S).map
      (HomologicalComplex.homologyFunctor _ _ n)).Exact :=
  (shortExact_relativeTwistedCoeffShortComplex P k M hS).homology_exact₂ n

/-- Exactness at `Hⁿ(X, A; S.X₁, M)` in the relative local-system coefficient long exact
sequence. -/
theorem relativeTwistedCohomology_exact_coeff₃ [Injective M]
    {S : ShortComplex (LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (comp_relativeTwistedCohomologyCoeffδ P k M hS n m h)).Exact :=
  (shortExact_relativeTwistedCoeffShortComplex P k M hS).homology_exact₃ n m (by simpa)

end LocalSystemConnecting

end RelativeCoefficients

/-! ### Section 3: Direct Local-Coefficient Cochain Coboundary Evaluation -/

section DirectCochains

variable {R : Type u} [Ring R] {X : TopCat.{v}}

/-- **Direct local-coefficient coboundary formula**: evaluating the alternating coface coboundary
of a cosimplicial local-coefficient `n`-cochain `c : (L.cochains).obj ⦋n⦌` on an `(n + 1)`-simplex
`σ` via `LocalCoefficientSystem.cochainsEval` splits into the zeroth-face value transported back
along the edge from vertex `1` to vertex `0`, plus the alternating sum of the remaining face values
identified across equal initial vertices. -/
@[simp]
theorem directCochainsEval_coboundary_simp (L : LocalCoefficientSystem.{u, v, w} R X)
    (n : ℕ) (c : (L.cochains).obj ⦋n⦌) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    LocalCoefficientSystem.cochainsEval L σ
        (((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains).d n (n + 1) c) =
      L.map (LocalCoefficientSystem.pathTransport σ
          (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin (n + 2)))
            (SimplexCategory.toTopInitialVertex ⦋n⦌))
          (SimplexCategory.toTopInitialVertex ⦋n + 1⦌))
          (LocalCoefficientSystem.cochainsEval L
            ((TopCat.toSSet.obj X).map (SimplexCategory.δ (0 : Fin (n + 2))).op σ) c) +
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
          eqToHom (congrArg L.obj
            (LocalCoefficientSystem.initialVertex_eq_initialVertex_map
              (SimplexCategory.δ j.succ).op σ
              (SimplexCategory.δ_toOrderHom_zero (Fin.succ_ne_zero j))).symm)
            (LocalCoefficientSystem.cochainsEval L
              ((TopCat.toSSet.obj X).map (SimplexCategory.δ j.succ).op σ) c) := by
  have hd : ((((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains).d n (n + 1)).hom :
      (L.cochains).obj ⦋n⦌ →ₗ[R] (L.cochains).obj ⦋n + 1⦌) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ((L.cochains).map (SimplexCategory.δ i)).hom := by
    simp only [AlgebraicTopology.alternatingCofaceMapComplex,
      AlgebraicTopology.AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
      AlgebraicTopology.AlternatingCofaceMapComplex.objD, CosimplicialObject.δ,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    rfl
  have heval : (((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains).d n (n + 1) c :
      (L.cochains).obj ⦋n + 1⦌) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ((L.cochains).map (SimplexCategory.δ i)).hom) c :=
    congrArg (fun φ : (L.cochains).obj ⦋n⦌ →ₗ[R] (L.cochains).obj ⦋n + 1⦌ ↦ φ c) hd
  rw [heval, LinearMap.sum_apply, map_sum, Fin.sum_univ_succ]
  simp only [LinearMap.smul_apply, map_zsmul, Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ]
  have h0 : LocalCoefficientSystem.cochainsEval L σ
      (((L.cochains).map (SimplexCategory.δ (0 : Fin (n + 2)))).hom c) =
      L.map (LocalCoefficientSystem.pathTransport σ
          (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin (n + 2)))
            (SimplexCategory.toTopInitialVertex ⦋n⦌))
          (SimplexCategory.toTopInitialVertex ⦋n + 1⦌))
        (LocalCoefficientSystem.cochainsEval L
          ((TopCat.toSSet.obj X).map (SimplexCategory.δ (0 : Fin (n + 2))).op σ) c) :=
    (LocalCoefficientSystem.cochains_map_eval L (SimplexCategory.δ (0 : Fin (n + 2))) c σ).trans
      (congrArg (fun f ↦ L.map f _)
        (LocalCoefficientSystem.inv_vertexTransport (SimplexCategory.δ (0 : Fin (n + 2))).op σ))
  rw [h0]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  refine (LocalCoefficientSystem.cochains_map_eval L (SimplexCategory.δ j.succ) c σ).trans ?_
  rw [LocalCoefficientSystem.vertexTransport_eq_eqToHom (SimplexCategory.δ j.succ).op σ
    (SimplexCategory.δ_toOrderHom_zero (Fin.succ_ne_zero j)), inv_eqToHom, eqToHom_map]

/-- Direct coboundary formula for `L.cochainComplex` via `cochainComplexEval`. -/
theorem directCochainComplexEval_coboundary_simp (L : LocalCoefficientSystem.{u, v, w} R X)
    (n : ℕ) (c : (L.cochainComplex).X n) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    LocalCoefficientSystem.cochainComplexEval L (n + 1) σ ((L.cochainComplex).d n (n + 1) c) =
      L.map (LocalCoefficientSystem.pathTransport σ
          (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin (n + 2)))
            (SimplexCategory.toTopInitialVertex ⦋n⦌))
          (SimplexCategory.toTopInitialVertex ⦋n + 1⦌))
          (LocalCoefficientSystem.cochainComplexEval L n
            ((TopCat.toSSet.obj X).map (SimplexCategory.δ (0 : Fin (n + 2))).op σ) c) +
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
          eqToHom (congrArg L.obj
            (LocalCoefficientSystem.initialVertex_eq_initialVertex_map
              (SimplexCategory.δ j.succ).op σ
              (SimplexCategory.δ_toOrderHom_zero (Fin.succ_ne_zero j))).symm)
            (LocalCoefficientSystem.cochainComplexEval L n
              ((TopCat.toSSet.obj X).map (SimplexCategory.δ j.succ).op σ) c) := by
  rw [LocalCoefficientSystem.cochainComplex_d_eval, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ,
    LocalCoefficientSystem.cochainComplex_face_eval_zero]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LocalCoefficientSystem.cochainComplex_face_eval_of_ne_zero L (Fin.succ_ne_zero j)]

/-- Degree-zero specialization of `directCochainsEval_coboundary_simp`. -/
theorem directCochainsEval_coboundary_zero (L : LocalCoefficientSystem.{u, v, w} R X)
    (c : (L.cochains).obj ⦋0⦌) (σ : (TopCat.toSSet.obj X) _⦋1⦌) :
    LocalCoefficientSystem.cochainsEval L σ
        (((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains).d 0 1 c) =
      L.map (LocalCoefficientSystem.pathTransport σ
          (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2))
            (SimplexCategory.toTopInitialVertex ⦋0⦌))
          (SimplexCategory.toTopInitialVertex ⦋1⦌))
          (LocalCoefficientSystem.cochainsEval L
            ((TopCat.toSSet.obj X).map (SimplexCategory.δ (0 : Fin 2)).op σ) c) -
        eqToHom (congrArg L.obj
          (LocalCoefficientSystem.initialVertex_eq_initialVertex_map
            (SimplexCategory.δ (1 : Fin 2)).op σ
            (SimplexCategory.δ_toOrderHom_zero (by decide))).symm)
          (LocalCoefficientSystem.cochainsEval L
            ((TopCat.toSSet.obj X).map (SimplexCategory.δ (1 : Fin 2)).op σ) c) := by
  rw [directCochainsEval_coboundary_simp, Fin.sum_univ_one]; simp [sub_eq_add_neg]

/-- For a constant local coefficient system, direct coboundary evaluation reduces to the ordinary
alternating sum of face evaluations. -/
theorem directCochainsEval_coboundary_constant (M : ModuleCat.{w} R) (n : ℕ)
    (c : (((LocalCoefficientSystem.constantFunctor X).obj M).cochainComplex).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    LocalCoefficientSystem.cochainComplexEval ((LocalCoefficientSystem.constantFunctor X).obj M)
        (n + 1) σ
        ((((LocalCoefficientSystem.constantFunctor X).obj M).cochainComplex).d n (n + 1) c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        LocalCoefficientSystem.cochainComplexEval ((LocalCoefficientSystem.constantFunctor X).obj M)
          n ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ) c :=
  LocalCoefficientSystem.cochainComplex_d_eval_constant M n c σ

/-- Iterated coboundary evaluation on any singular simplex vanishes (`d² = 0`). -/
@[simp]
theorem directCochainsEval_d_comp_d (L : LocalCoefficientSystem.{u, v, w} R X)
    (n : ℕ) (c : (L.cochains).obj ⦋n⦌) (σ : (TopCat.toSSet.obj X) _⦋n + 2⦌) :
    LocalCoefficientSystem.cochainsEval L σ
        (((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains).d (n + 1) (n + 2)
          (((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains).d n (n + 1) c)) =
      0 := by
  have h : (((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains).d (n + 1) (n + 2)
      (((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains).d n (n + 1) c) :
      (L.cochains).obj ⦋n + 2⦌) = 0 := congrArg
    (fun φ : (L.cochains).obj ⦋n⦌ ⟶ (L.cochains).obj ⦋n + 2⦌ ↦ φ.hom c)
    (HomologicalComplex.d_comp_d
      ((AlgebraicTopology.alternatingCofaceMapComplex _).obj L.cochains) n (n + 1) (n + 2))
  rw [h]; exact map_zero (LocalCoefficientSystem.cochainsEval L σ)

/-- Direct coboundary evaluation commutes with morphisms of local coefficient systems. -/
theorem directCochainsEval_coboundary_coefficientMap
    {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (n : ℕ)
    (c : (L.cochainComplex).X n) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    LocalCoefficientSystem.cochainComplexEval K (n + 1) σ
        ((K.cochainComplex).d n (n + 1)
          ((LocalCoefficientSystem.cochainComplexCoefficientMap η).f n c)) =
      η.app (LocalCoefficientSystem.initialVertex σ)
        (LocalCoefficientSystem.cochainComplexEval L (n + 1) σ
          ((L.cochainComplex).d n (n + 1) c)) := by
  have hcomm := congrArg (fun φ ↦ LocalCoefficientSystem.cochainComplexEval K (n + 1) σ (φ c))
    ((LocalCoefficientSystem.cochainComplexCoefficientMap η).comm n (n + 1))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    LocalCoefficientSystem.cochainComplexCoefficientMap_eval] at hcomm
  exact hcomm

/-- Direct coboundary evaluation commutes with pullback along continuous maps. -/
theorem directCochainsEval_coboundary_pullback {Y : TopCat.{v}} (f : Y ⟶ X)
    (L : LocalCoefficientSystem.{u, v, w} R X) (n : ℕ)
    (c : (L.cochainComplex).X n) (σ : (TopCat.toSSet.obj Y) _⦋n + 1⦌) :
    LocalCoefficientSystem.cochainComplexEval ((LocalCoefficientSystem.pullback f.hom).obj L)
        (n + 1) σ
        ((((LocalCoefficientSystem.pullback f.hom).obj L).cochainComplex).d n (n + 1)
          ((LocalCoefficientSystem.cochainComplexPullback f L).f n c)) =
      LocalCoefficientSystem.cochainComplexEval L (n + 1) ((TopCat.toSSet.map f).app _ σ)
        ((L.cochainComplex).d n (n + 1) c) := by
  have hcomm := congrArg (fun φ ↦ LocalCoefficientSystem.cochainComplexEval
      ((LocalCoefficientSystem.pullback f.hom).obj L) (n + 1) σ (φ c))
    ((LocalCoefficientSystem.cochainComplexPullback f L).comm n (n + 1))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    LocalCoefficientSystem.cochainComplexPullback_eval] at hcomm
  exact hcomm

end DirectCochains

/-! ### Section 4: Twisted Kronecker Pairing & Universal Coefficient Duality -/

section TwistedKronecker

variable {R : Type u} [Ring R]

section Absolute

variable {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)
  (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)

/-- **The twisted Kronecker pairing** for absolute twisted singular cohomology:
`Hⁿ(X; L, M) →ₗ[k] (Hₙ(X; L) ⟶ M)`. -/
def twistedKronecker (n : ℕ) :
    L.twistedCohomology k M n →ₗ[k] (L.twistedHomology n ⟶ M) :=
  TauCeti.ChainComplex.kronecker k L.twistedChainComplex M n

theorem twistedKronecker_def (n : ℕ) :
    twistedKronecker L k M n = TauCeti.ChainComplex.kronecker k L.twistedChainComplex M n := by
  rfl

@[simp, reassoc]
theorem twistedKronecker_homologyπ (n : ℕ) (φ : (L.twistedCochainComplex k M).cycles n) :
    L.twistedChainComplex.homologyπ n ≫
        twistedKronecker L k M n ((L.twistedCochainComplex k M).homologyπ n φ) =
      L.twistedChainComplex.iCycles n ≫ (L.twistedCochainComplex k M).iCycles n φ :=
  TauCeti.ChainComplex.kronecker_homologyπ n φ

/-- Naturality of the absolute twisted Kronecker pairing in morphisms of local systems. -/
theorem twistedKronecker_naturality_coefficient
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) (n : ℕ)
    (α : K.twistedCohomology k M n) :
    twistedKronecker L k M n (LocalCoefficientSystem.twistedCohomologyCoefficientMap k M η n α) =
      LocalCoefficientSystem.twistedHomologyCoefficientMap η n ≫ twistedKronecker K k M n α :=
  TauCeti.ChainComplex.kronecker_naturality
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap η) n α

/-- Naturality of the absolute twisted Kronecker pairing under continuous maps. -/
theorem twistedKronecker_naturality_space {Y : TopCat.{v}} (f : X ⟶ Y)
    (L : LocalCoefficientSystem.{u, v, max v w} R Y) (n : ℕ)
    (α : L.twistedCohomology k M n) :
    twistedKronecker ((LocalCoefficientSystem.pullback f.hom).obj L) k M n
        (LocalCoefficientSystem.twistedCohomologyMap k M f L n α) =
      LocalCoefficientSystem.twistedHomologyMap f L n ≫ twistedKronecker L k M n α :=
  TauCeti.ChainComplex.kronecker_naturality
    (LocalCoefficientSystem.twistedChainComplexMap f L) n α

/-- Degree-zero universal coefficient bijectivity for absolute twisted Kronecker evaluation. -/
theorem twistedKronecker_bijective_zero :
    Function.Bijective (twistedKronecker L k M 0) :=
  TauCeti.ChainComplex.kronecker_bijective_of_isIso 0

/-- Degree-zero absolute twisted Kronecker `k`-linear equivalence. -/
def twistedKroneckerZeroEquiv :
    L.twistedCohomology k M 0 ≃ₗ[k] (L.twistedHomology 0 ⟶ M) :=
  LinearEquiv.ofBijective (twistedKronecker L k M 0) (twistedKronecker_bijective_zero L k M)

@[simp]
theorem twistedKroneckerZeroEquiv_apply (α : L.twistedCohomology k M 0) :
    twistedKroneckerZeroEquiv L k M α = twistedKronecker L k M 0 α := by rfl

/-- For an injective value module `M`, the absolute twisted Kronecker map is a `k`-linear
equivalence in every degree `n`. -/
def twistedKroneckerEquiv [Injective M] (n : ℕ) :
    L.twistedCohomology k M n ≃ₗ[k] (L.twistedHomology n ⟶ M) :=
  TauCeti.ChainComplex.kroneckerEquiv k L.twistedChainComplex M n

@[simp]
theorem twistedKroneckerEquiv_apply [Injective M] (n : ℕ) (α : L.twistedCohomology k M n) :
    twistedKroneckerEquiv L k M n α = twistedKronecker L k M n α :=
  TauCeti.ChainComplex.kroneckerEquiv_apply n α

/-- Compatibility between the absolute twisted Kronecker pairing for a constant local system
`(constantFunctor X).obj N` and `TopCat.singularKronecker`. -/
theorem constantCoeff_abs_kroneckerPairing_compat (X : TopCat.{v})
    (N : ModuleCat.{max v w} R) (n : ℕ)
    (α : ((LocalCoefficientSystem.constantFunctor X).obj N).twistedCohomology k M n) :
    (LocalCoefficientSystem.twistedHomologyConstantIso X N n).hom ≫
        X.singularKronecker (R := N) (M := M) k n
          ((LocalCoefficientSystem.twistedCohomologyConstantIso k M X N n).hom α) =
      twistedKronecker ((LocalCoefficientSystem.constantFunctor X).obj N) k M n α := by
  have hhom : X.singularKronecker (R := N) (M := M) k n
        ((LocalCoefficientSystem.twistedCohomologyConstantIso k M X N n).hom α) =
      (LocalCoefficientSystem.twistedHomologyConstantIso X N n).inv ≫
        twistedKronecker ((LocalCoefficientSystem.constantFunctor X).obj N) k M n α := by
    rw [TopCat.singularKronecker_def, twistedKronecker_def,
      LocalCoefficientSystem.twistedCohomologyConstantIso_hom,
      LocalCoefficientSystem.twistedCochainComplexConstantIso_hom,
      LocalCoefficientSystem.twistedHomologyConstantIso_inv]
    exact TauCeti.ChainComplex.kronecker_naturality
      (k := k) (Y := M) (LocalCoefficientSystem.twistedChainComplexConstantIso X N).inv n α
  rw [hhom, Iso.hom_inv_id_assoc]

end Absolute

section Relative

variable (P : TopPair.{v}) (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
  (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)

/-- **The relative twisted Kronecker pairing**
`Hⁿ(X, A; L, M) →ₗ[k] (Hₙ(X, A; L) ⟶ M)`. -/
def relativeTwistedKronecker (n : ℕ) :
    P.twistedCohomology L k M n →ₗ[k] (P.twistedHomology L n ⟶ M) :=
  TauCeti.ChainComplex.kronecker k (P.twistedChainComplex L) M n

theorem relativeTwistedKronecker_def (n : ℕ) :
    relativeTwistedKronecker P L k M n =
      TauCeti.ChainComplex.kronecker k (P.twistedChainComplex L) M n := by rfl

@[simp, reassoc]
theorem relativeTwistedKronecker_homologyπ (n : ℕ)
    (φ : (P.twistedCochainComplex L k M).cycles n) :
    (P.twistedChainComplex L).homologyπ n ≫
        relativeTwistedKronecker P L k M n ((P.twistedCochainComplex L k M).homologyπ n φ) =
      (P.twistedChainComplex L).iCycles n ≫ (P.twistedCochainComplex L k M).iCycles n φ :=
  TauCeti.ChainComplex.kronecker_homologyπ n φ

/-- Naturality of the relative twisted Kronecker pairing in morphisms of local systems. -/
theorem relativeTwistedKronecker_naturality_coefficient
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K) (n : ℕ)
    (α : P.twistedCohomology K k M n) :
    relativeTwistedKronecker P L k M n (P.twistedCohomologyCoefficientMap k M η n α) =
      P.twistedHomologyCoefficientMap η n ≫ relativeTwistedKronecker P K k M n α :=
  TauCeti.ChainComplex.kronecker_naturality (P.twistedChainComplexCoefficientMap η) n α

/-- Compatibility between relative and absolute twisted Kronecker pairings via `π`. -/
theorem relativeTwistedKronecker_twistedCohomologyπ (n : ℕ)
    (α : P.twistedCohomology L k M n) :
    twistedKronecker L k M n (P.twistedCohomologyπ L k M n α) =
      P.twistedHomologyπ L n ≫ relativeTwistedKronecker P L k M n α :=
  TauCeti.ChainComplex.kronecker_naturality (P.twistedChainComplexπ L) n α

/-- Degree-zero universal coefficient bijectivity for relative twisted Kronecker evaluation. -/
theorem relativeTwistedKronecker_bijective_zero :
    Function.Bijective (relativeTwistedKronecker P L k M 0) :=
  TauCeti.ChainComplex.kronecker_bijective_of_isIso 0

/-- Degree-zero relative twisted Kronecker `k`-linear equivalence. -/
def relativeTwistedKroneckerZeroEquiv :
    P.twistedCohomology L k M 0 ≃ₗ[k] (P.twistedHomology L 0 ⟶ M) :=
  LinearEquiv.ofBijective (relativeTwistedKronecker P L k M 0)
    (relativeTwistedKronecker_bijective_zero P L k M)

@[simp]
theorem relativeTwistedKroneckerZeroEquiv_apply (α : P.twistedCohomology L k M 0) :
    relativeTwistedKroneckerZeroEquiv P L k M α = relativeTwistedKronecker P L k M 0 α := by rfl

/-- For an injective value module `M`, the relative twisted Kronecker map is a `k`-linear
equivalence in every degree `n`. -/
def relativeTwistedKroneckerEquiv [Injective M] (n : ℕ) :
    P.twistedCohomology L k M n ≃ₗ[k] (P.twistedHomology L n ⟶ M) :=
  TauCeti.ChainComplex.kroneckerEquiv k (P.twistedChainComplex L) M n

@[simp]
theorem relativeTwistedKroneckerEquiv_apply [Injective M] (n : ℕ)
    (α : P.twistedCohomology L k M n) :
    relativeTwistedKroneckerEquiv P L k M n α = relativeTwistedKronecker P L k M n α :=
  TauCeti.ChainComplex.kroneckerEquiv_apply n α

/-- **Constant-coefficient relative Kronecker compatibility**: for a constant local system
`(constantFunctor P.fst).obj N`, the relative twisted Kronecker pairing agrees with
`TopPair.singularKronecker` across `TopPair.twistedCohomologyConstantIso` and
`TopPair.twistedHomologyConstantIso`. -/
theorem constantCoeff_kroneckerPairing_compat (N : ModuleCat.{max v w} R) (n : ℕ)
    (α : P.twistedCohomology ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M n) :
    (P.twistedHomologyConstantIso N n).hom ≫
        P.singularKronecker (R := N) (M := M) k n
          ((P.twistedCohomologyConstantIso k M N n).hom α) =
      relativeTwistedKronecker P
        ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M n α := by
  have hhom : P.singularKronecker (R := N) (M := M) k n
        ((P.twistedCohomologyConstantIso k M N n).hom α) =
      (P.twistedHomologyConstantIso N n).inv ≫ relativeTwistedKronecker P
        ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M n α := by
    rw [TopPair.singularKronecker_def, relativeTwistedKronecker_def,
      TopPair.twistedCohomologyConstantIso_hom, TopPair.twistedCochainComplexConstantIso_hom,
      TopPair.twistedHomologyConstantIso_inv]
    exact TauCeti.ChainComplex.kronecker_naturality
      (k := k) (Y := M) (P.twistedChainComplexConstantIso N).inv n α
  rw [hhom, Iso.hom_inv_id_assoc]

/-- Compatibility between `relativeTwistedKroneckerZeroEquiv` and
`TopPair.singularKroneckerZeroEquiv` for constant local systems. -/
theorem constantCoeff_kroneckerZeroEquiv_compat (N : ModuleCat.{max v w} R)
    (α : P.twistedCohomology ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M 0) :
    (P.twistedHomologyConstantIso N 0).hom ≫
        P.singularKroneckerZeroEquiv (R := N) (M := M) k
          ((P.twistedCohomologyConstantIso k M N 0).hom α) =
      relativeTwistedKroneckerZeroEquiv P
        ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M α := by
  rw [TopPair.singularKroneckerZeroEquiv_apply, relativeTwistedKroneckerZeroEquiv_apply]
  exact constantCoeff_kroneckerPairing_compat P k M N 0 α

/-- Compatibility between `relativeTwistedKroneckerEquiv` and `TopPair.singularKroneckerEquiv`
for constant local systems and injective value modules `M`. -/
theorem constantCoeff_kroneckerEquiv_compat [Injective M] (N : ModuleCat.{max v w} R) (n : ℕ)
    (α : P.twistedCohomology ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M n) :
    (P.twistedHomologyConstantIso N n).hom ≫
        P.singularKroneckerEquiv (R := N) (M := M) k n
          ((P.twistedCohomologyConstantIso k M N n).hom α) =
      relativeTwistedKroneckerEquiv P
        ((LocalCoefficientSystem.constantFunctor P.fst).obj N) k M n α := by
  rw [TopPair.singularKroneckerEquiv_apply, relativeTwistedKroneckerEquiv_apply]
  exact constantCoeff_kroneckerPairing_compat P k M N n α

end Relative

end TwistedKronecker

/-! ### Section 5: Split Relative Universal Coefficient Exact Sequence -/

section RelativeUCT

variable {k : Type w} [CommRing k]
  [∀ M : ModuleCat.{w} k, HasProjectiveDimensionLE M 1]
  (P : TopPair.{w}) (R : ModuleCat.{w} k) [Projective R] (M : ModuleCat.{w} k)

private def extPrecompLinear {A B : ModuleCat.{w} k} (f : A ⟶ B) (M : ModuleCat.{w} k) :
    Ext.{w} B M 1 →ₗ[k] Ext.{w} A M 1 where
  toFun e := (Ext.mk₀ f).comp e (zero_add 1)
  map_add' e₁ e₂ := (Ext.precomp (Ext.mk₀ f) M (zero_add 1)).map_add e₁ e₂
  map_smul' r e := Ext.comp_smul (Ext.mk₀ f) e (zero_add 1) r

private def extPrecompLinearEquiv {A B : ModuleCat.{w} k} (e : A ≅ B) (M : ModuleCat.{w} k) :
    Ext.{w} B M 1 ≃ₗ[k] Ext.{w} A M 1 :=
  LinearEquiv.ofLinearMap (extPrecompLinear e.hom M) (extPrecompLinear e.inv M)
    (LinearMap.ext fun x ↦ by
      change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add 1)) (zero_add 1) = x
      rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), Ext.mk₀_comp_mk₀,
        Iso.hom_inv_id, Ext.mk₀_id_comp])
    (LinearMap.ext fun x ↦ by
      change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add 1)) (zero_add 1) = x
      rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), Ext.mk₀_comp_mk₀,
        Iso.inv_hom_id, Ext.mk₀_id_comp])

/-- The universal-coefficient short complex in `ModuleCat.{w} k`:
`Ext¹(Hₙ(X, A; R), M) ⟶ Hⁿ⁺¹(X, A; R, M) ⟶ Hom(Hₙ₊₁(X, A; R), M)`. -/
abbrev relativeSingularUCTShortComplex (n : ℕ) : ShortComplex (ModuleCat.{w} k) :=
  ShortComplex.mk (ModuleCat.ofHom (P.singularExtToCohomology R M n))
    (ModuleCat.ofHom (P.singularKronecker (R := R) (M := M) k (n + 1)))
    (ModuleCat.hom_ext <| LinearMap.ext fun e ↦ P.singularKronecker_singularExtToCohomology R M n e)

/-- **Relative singular universal-coefficient short exact sequence**: over a hereditary commutative
ring `k` with projective coefficient module `R`, the sequence
`0 ⟶ Ext¹(Hₙ(X, A; R), M) ⟶ Hⁿ⁺¹(X, A; R, M) ⟶ Hom(Hₙ₊₁(X, A; R), M) ⟶ 0` is short exact in
`ModuleCat k`. -/
theorem singularKronecker_extExactSequence (n : ℕ) :
    (relativeSingularUCTShortComplex P R M n).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
    (P.exact_singularExtToCohomology_singularKronecker R M n x).1 hx
  mono_f := (ModuleCat.mono_iff_injective _).2 (P.singularExtToCohomology_injective R M n)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (P.singularKronecker_surjective R M (n + 1))

/-- The relative singular universal-coefficient short exact sequence splits in `ModuleCat k` via
`TopPair.singularKroneckerSection`. -/
theorem singularKronecker_extExactSequence_isSplitEpi (n : ℕ) :
    IsSplitEpi (relativeSingularUCTShortComplex P R M n).g :=
  ⟨⟨ModuleCat.ofHom (P.singularKroneckerSection R M (n + 1)), ModuleCat.hom_ext <| LinearMap.ext
    fun g ↦ P.singularKronecker_singularKroneckerSection R M (n + 1) g⟩⟩

/-- Transported `Ext¹`-inclusion into constant-coefficient relative twisted cohomology. -/
def constantTwistedExtToCohomology (n : ℕ) :
    Ext.{w} (P.twistedHomology ((LocalCoefficientSystem.constantFunctor P.fst).obj R) n) M 1 →ₗ[k]
      P.twistedCohomology ((LocalCoefficientSystem.constantFunctor P.fst).obj R) k M (n + 1) :=
  ((P.twistedCohomologyConstantIso k M R (n + 1)).inv.hom).comp
    ((P.singularExtToCohomology R M n).comp
      (extPrecompLinear (P.twistedHomologyConstantIso R n).inv M))

@[simp]
theorem constantTwistedExtToCohomology_apply (n : ℕ)
    (e : Ext.{w}
      (P.twistedHomology ((LocalCoefficientSystem.constantFunctor P.fst).obj R) n) M 1) :
    constantTwistedExtToCohomology P R M n e =
      (P.twistedCohomologyConstantIso k M R (n + 1)).inv
        (P.singularExtToCohomology R M n
          ((Ext.mk₀ (P.twistedHomologyConstantIso R n).inv).comp e (zero_add 1))) := by rfl

/-- Transported Kronecker splitting section for constant-coefficient relative twisted cohomology. -/
def constantTwistedKroneckerSection (n : ℕ) :
    (P.twistedHomology ((LocalCoefficientSystem.constantFunctor P.fst).obj R) n ⟶ M) →ₗ[k]
      P.twistedCohomology ((LocalCoefficientSystem.constantFunctor P.fst).obj R) k M n :=
  ((P.twistedCohomologyConstantIso k M R n).inv.hom).comp
    ((P.singularKroneckerSection R M n).comp
      (Linear.homCongr k (P.twistedHomologyConstantIso R n) (Iso.refl M)).toLinearMap)

theorem constantTwistedKroneckerSection_apply (n : ℕ)
    (g : P.twistedHomology ((LocalCoefficientSystem.constantFunctor P.fst).obj R) n ⟶ M) :
    constantTwistedKroneckerSection P R M n g =
      (P.twistedCohomologyConstantIso k M R n).inv
        (P.singularKroneckerSection R M n
          ((P.twistedHomologyConstantIso R n).inv ≫ g ≫ 𝟙 M)) := by rfl

omit [∀ M : ModuleCat.{w} k, HasProjectiveDimensionLE M 1] [Projective R] in
private theorem twistedCohomologyConstantIso_hom_inv_apply (n : ℕ)
    (y : P.singularCohomology R k M n) :
    (P.twistedCohomologyConstantIso k M R n).hom
      ((P.twistedCohomologyConstantIso k M R n).inv y) = y := by
  have := congrArg (fun φ ↦ φ.hom y) (P.twistedCohomologyConstantIso k M R n).inv_hom_id
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    using this

@[simp]
theorem relativeTwistedKronecker_constantTwistedKroneckerSection (n : ℕ)
    (g : P.twistedHomology ((LocalCoefficientSystem.constantFunctor P.fst).obj R) n ⟶ M) :
    relativeTwistedKronecker P ((LocalCoefficientSystem.constantFunctor P.fst).obj R) k M n
        (constantTwistedKroneckerSection P R M n g) = g := by
  rw [← constantCoeff_kroneckerPairing_compat, constantTwistedKroneckerSection_apply,
    twistedCohomologyConstantIso_hom_inv_apply, P.singularKronecker_singularKroneckerSection]
  simp

/-- The universal-coefficient short complex for constant-coefficient relative twisted cohomology. -/
abbrev constantTwistedUCTShortComplex (n : ℕ) : ShortComplex (ModuleCat.{w} k) :=
  ShortComplex.mk (ModuleCat.ofHom (constantTwistedExtToCohomology P R M n))
    (ModuleCat.ofHom (relativeTwistedKronecker P
      ((LocalCoefficientSystem.constantFunctor P.fst).obj R) k M (n + 1)))
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro e
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_zero, LinearMap.zero_apply, ← constantCoeff_kroneckerPairing_compat,
        constantTwistedExtToCohomology_apply, twistedCohomologyConstantIso_hom_inv_apply,
        P.singularKronecker_singularExtToCohomology, comp_zero])

/-- Canonical isomorphism between `constantTwistedUCTShortComplex` and
`relativeSingularUCTShortComplex`. -/
def constantTwistedUCTShortComplexIso (n : ℕ) :
    constantTwistedUCTShortComplex P R M n ≅ relativeSingularUCTShortComplex P R M n :=
  ShortComplex.isoMk
    (extPrecompLinearEquiv (P.twistedHomologyConstantIso R n).symm M).toModuleIso
    (P.twistedCohomologyConstantIso k M R (n + 1))
    (Linear.homCongr k (P.twistedHomologyConstantIso R (n + 1)) (Iso.refl M)).toModuleIso
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro _e
      exact (twistedCohomologyConstantIso_hom_inv_apply P R M (n + 1) _).symm)
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
      change P.singularKronecker (R := R) (M := M) k (n + 1)
          ((P.twistedCohomologyConstantIso k M R (n + 1)).hom α) =
        (P.twistedHomologyConstantIso R (n + 1)).inv ≫ relativeTwistedKronecker P
          ((LocalCoefficientSystem.constantFunctor P.fst).obj R) k M (n + 1) α ≫ 𝟙 M
      rw [Category.comp_id, ← constantCoeff_kroneckerPairing_compat, Iso.inv_hom_id_assoc])

@[simp]
theorem constantTwistedUCTShortComplexIso_hom_τ₂ (n : ℕ) :
    (constantTwistedUCTShortComplexIso P R M n).hom.τ₂ =
      (P.twistedCohomologyConstantIso k M R (n + 1)).hom := by rfl

@[simp]
theorem constantTwistedUCTShortComplexIso_inv_τ₂ (n : ℕ) :
    (constantTwistedUCTShortComplexIso P R M n).inv.τ₂ =
      (P.twistedCohomologyConstantIso k M R (n + 1)).inv := by rfl

theorem constantTwistedUCTShortComplexIso_eq (n : ℕ) :
    (constantTwistedUCTShortComplexIso P R M n).hom.τ₂ =
        (P.twistedCohomologyConstantIso k M R (n + 1)).hom ∧
      (constantTwistedUCTShortComplexIso P R M n).inv.τ₂ =
        (P.twistedCohomologyConstantIso k M R (n + 1)).inv := by
  exact ⟨rfl, rfl⟩

/-- **Constant-coefficient relative twisted universal-coefficient short exact sequence**: the
twisted UCT sequence for `(constantFunctor P.fst).obj R` is short exact and split. -/
theorem constantTwisted_singularKronecker_extExactSequence (n : ℕ) :
    (constantTwistedUCTShortComplex P R M n).ShortExact :=
  ShortComplex.shortExact_of_iso (constantTwistedUCTShortComplexIso P R M n).symm
    (singularKronecker_extExactSequence P R M n)

/-- For a pair `P` with empty subspace, `relativeSingularUCTShortComplex P R M n` is isomorphic to
the absolute universal-coefficient short complex of `P.fst`. -/
def relativeEmptySingularUCTIsoAbs [IsEmpty P.snd] (n : ℕ) :
    relativeSingularUCTShortComplex P R M n ≅
      ShortComplex.mk (ModuleCat.ofHom (P.fst.singularExtToCohomology R M n))
        (ModuleCat.ofHom (P.fst.singularKronecker (R := R) (M := M) k (n + 1)))
        (ModuleCat.hom_ext <| LinearMap.ext fun e ↦
          (P.fst.exact_singularExtToCohomology_singularKronecker R M n
            (P.fst.singularExtToCohomology R M n e)).2 ⟨e, rfl⟩) :=
  let hIsoHom (j : ℕ) : IsIso (P.singularHomologyπ R j) := by
    have : IsIso (P.singularChainComplexπ R) := SSetPair.isIso_chainComplexπ _ R
    exact (HomologicalComplex.homologyFunctor _ _ j).map_isIso _
  let eHom (j : ℕ) := @asIso _ _ _ _ (P.singularHomologyπ R j) (hIsoHom j)
  ShortComplex.isoMk (extPrecompLinearEquiv (eHom n) M).toModuleIso
    (@asIso _ _ _ _ (P.singularCohomologyπ R k M (n + 1))
      (TopPair.isIso_singularCohomologyπ_of_isEmpty P R k M (n + 1)))
    (Linear.homCongr k (eHom (n + 1)).symm (Iso.refl M)).toModuleIso
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro e
      exact (P.singularCohomologyπ_singularExtToCohomology R M n e).symm)
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
      change P.fst.singularKronecker (R := R) (M := M) k (n + 1)
          (P.singularCohomologyπ R k M (n + 1) α) =
        P.singularHomologyπ R (n + 1) ≫
          P.singularKronecker (R := R) (M := M) k (n + 1) α ≫ 𝟙 M
      rw [Category.comp_id]
      exact P.singularKronecker_singularCohomologyπ k (n + 1) α)

@[simp]
theorem relativeEmptySingularUCTIsoAbs_eq [IsEmpty P.snd] (n : ℕ) :
    (relativeEmptySingularUCTIsoAbs P R M n).hom.τ₂ =
      P.singularCohomologyπ R k M (n + 1) := by rfl

end RelativeUCT

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Canonical isomorphism `Hⁿ(Dⁿ, ∂Dⁿ; ℤ_, ℤ) ≅ ℤ` for the integral disk-boundary pair `(Dⁿ, ∂Dⁿ)`
with constant `ℤ` local coefficients, built via `TopPair.twistedCohomologyConstantIso` and
`TopPair.singularCohomologyDiskBoundaryPairEquiv`. -/
def relativeTwistedCohomologyDiskBoundaryPairIntIso (n : ℕ) :
    (TauCeti.diskBoundaryPair.{0} n).twistedCohomology
        ((LocalCoefficientSystem.constantFunctor (TauCeti.diskBoundaryPair.{0} n).fst).obj
          (ModuleCat.of ℤ ℤ)) ℤ (ModuleCat.of ℤ ℤ) n ≅
      ModuleCat.of ℤ ℤ :=
  ((TauCeti.diskBoundaryPair.{0} n).twistedCohomologyConstantIso ℤ
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) n).trans
    (((TopPair.singularCohomologyDiskBoundaryPairEquiv.{0}
        (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) n).trans
        (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))).toModuleIso)

theorem relativeTwistedCohomologyDiskBoundaryPairIntIso_def (n : ℕ) :
    relativeTwistedCohomologyDiskBoundaryPairIntIso n =
      ((TauCeti.diskBoundaryPair.{0} n).twistedCohomologyConstantIso ℤ
          (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) n).trans
        (((TopPair.singularCohomologyDiskBoundaryPairEquiv.{0}
            (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) n).trans
            (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))).toModuleIso) := by
  rfl

/-- Non-vacuity witness on `(D², S¹) = (D², ∂D²)`: degree-2 integral relative twisted cohomology
is nontrivial, complementing the explicit `≅ ℤ` isomorphism. -/
theorem nontrivial_relativeTwistedCohomology_diskBoundaryPair_two_int :
    Nontrivial ((TauCeti.diskBoundaryPair.{0} 2).twistedCohomology
      ((LocalCoefficientSystem.constantFunctor (TauCeti.diskBoundaryPair.{0} 2).fst).obj
        (ModuleCat.of ℤ ℤ)) ℤ (ModuleCat.of ℤ ℤ) 2) :=
  (relativeTwistedCohomologyDiskBoundaryPairIntIso 2).toLinearEquiv.symm.injective.nontrivial

/-- Sharpness witness on `(D², S¹) = (D², ∂D²)`: off-degree (`m ≠ 2`) relative twisted cohomology
with constant `ℤ` coefficients vanishes (in particular in degrees `0` and `1`). -/
theorem isZero_relativeTwistedCohomology_diskBoundaryPair_two_int_of_ne {m : ℕ} (hm : m ≠ 2) :
    IsZero ((TauCeti.diskBoundaryPair.{0} 2).twistedCohomology
      ((LocalCoefficientSystem.constantFunctor (TauCeti.diskBoundaryPair.{0} 2).fst).obj
        (ModuleCat.of ℤ ℤ)) ℤ (ModuleCat.of ℤ ℤ) m) :=
  (TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne (ModuleCat.of ℤ ℤ)
    (ModuleCat.of ℤ ℤ) hm).of_iso
    ((TauCeti.diskBoundaryPair.{0} 2).twistedCohomologyConstantIso ℤ
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) m)

/-- Non-vacuity witness: on `(D¹, ∂D¹)` over `ℤ` with constant `ℤ` local coefficients, degree-one
relative twisted cohomology is nontrivial (and isomorphic to `ℤ` via
`relativeTwistedCohomologyDiskBoundaryPairIntIso 1`). -/
theorem nontrivial_relativeTwistedCohomology_diskBoundaryPair_one_int :
    Nontrivial ((TauCeti.diskBoundaryPair.{0} 1).twistedCohomology
      ((LocalCoefficientSystem.constantFunctor (TauCeti.diskBoundaryPair.{0} 1).fst).obj
        (ModuleCat.of ℤ ℤ)) ℤ (ModuleCat.of ℤ ℤ) 1) :=
  (relativeTwistedCohomologyDiskBoundaryPairIntIso 1).toLinearEquiv.symm.injective.nontrivial

/-- Sharpness witness: on `(D¹, ∂D¹)` over `ℤ` with constant `ℤ` local coefficients, degree-zero
relative twisted cohomology vanishes. -/
theorem isZero_relativeTwistedCohomology_diskBoundaryPair_one_int_zero :
    IsZero ((TauCeti.diskBoundaryPair.{0} 1).twistedCohomology
      ((LocalCoefficientSystem.constantFunctor (TauCeti.diskBoundaryPair.{0} 1).fst).obj
        (ModuleCat.of ℤ ℤ)) ℤ (ModuleCat.of ℤ ℤ) 0) :=
  TopPair.isZero_singularCohomology_diskBoundaryPair_one_int_zero.of_iso
    ((TauCeti.diskBoundaryPair.{0} 1).twistedCohomologyConstantIso ℤ
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) 0)

/-- Non-vacuity witness for empty-subspace reduction: on `(D¹, ∅)` over `ℤ`, the map from relative
to absolute degree-zero twisted cohomology is an isomorphism. -/
theorem isIso_relativeEmpty_twistedCohomologyπ_disk_one_int :
    IsIso ((TopPair.ofSubset (∅ : Set (TopCat.disk.{0} 1))).twistedCohomologyπ
      ((LocalCoefficientSystem.constantFunctor (TopCat.disk.{0} 1)).obj (ModuleCat.of ℤ ℤ))
      ℤ (ModuleCat.of ℤ ℤ) 0) :=
  let _ : IsEmpty (TopPair.ofSubset (∅ : Set (TopCat.disk.{0} 1))).snd :=
    Subtype.isEmpty_of_false fun _ ↦ Set.notMem_empty _
  isIso_twistedCohomologyπ_of_isEmpty _ _ ℤ (ModuleCat.of ℤ ℤ) 0

end Witnesses

end AlgebraicTopology.TwistedKroneckerInterop
