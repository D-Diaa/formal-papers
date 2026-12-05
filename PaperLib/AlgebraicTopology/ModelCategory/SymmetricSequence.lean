/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Defs
public import TauCeti.CategoryTheory.FiniteBijection

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Symmetric Sequences and Projective vs Levelwise Cofibrancy

This module develops the homotopical algebra of symmetric sequences `FiniteBijection ⥤ C` valued in
a category `C`, comparing projective cofibrations (defined by left lifting against levelwise trivial
fibrations) with levelwise cofibrations. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.ModelCategory.symmetricSeqLevelwiseCofibrations`,
  `PaperLib.AlgebraicTopology.ModelCategory.symmetricSeqLevelwiseFibrations`,
  `PaperLib.AlgebraicTopology.ModelCategory.symmetricSeqLevelwiseWeakEquivalences`,
  `PaperLib.AlgebraicTopology.ModelCategory.symmetricSeqLevelwiseTrivialFibrations`,
  `PaperLib.AlgebraicTopology.ModelCategory.symmetricSeqProjectiveCofibrations`,
  `PaperLib.AlgebraicTopology.ModelCategory.IsLevelwiseCofibrant`,
  `PaperLib.AlgebraicTopology.ModelCategory.IsProjectivelyCofibrant`: levelwise and projective
  homotopical classes and object predicates on `FiniteBijection ⥤ C`.
- `PaperLib.AlgebraicTopology.ModelCategory.finiteBijectionHomEquiv`,
  `PaperLib.AlgebraicTopology.ModelCategory.instFintypeFiniteBijectionHom`,
  `PaperLib.AlgebraicTopology.ModelCategory.freeSymmetricSeq`,
  `PaperLib.AlgebraicTopology.ModelCategory.isInitialFreeSymmetricSeqObjOfNe`,
  `PaperLib.AlgebraicTopology.ModelCategory.freeSymmetricSeqAdj`: finite hom-types, free symmetric
  sequence functor, and evaluation adjunction.
- `PaperLib.AlgebraicTopology.ModelCategory.ModuleCatIntProjective.instModelCategoryModuleCatInt`,
  `PaperLib.AlgebraicTopology.ModelCategory.trivialArityTwoInt`: scoped projective model structure
  on `ModuleCat.{0} ℤ` and arity-`2` trivial-`Σ₂` separation sequence.

## Main results

- `PaperLib.AlgebraicTopology.ModelCategory.isLevelwiseCofibrant_iff_initial_to`: levelwise
  cofibrancy characterization via `initial.to M`.
- `PaperLib.AlgebraicTopology.ModelCategory.freeSymmetricSeq_map_mem_projectiveCofibrations`,
  `PaperLib.AlgebraicTopology.ModelCategory.freeSymmetricSeq_map_mem_levelwiseCofibrations`,
  `retract_relativeCellComplex_freeSymmetricSeq_mem_projectiveCofibrations`,
  `retract_relativeCellComplex_freeSymmetricSeq_mem_levelwiseCofibrations`:
  free-generator and cellular projective-to-levelwise cofibrancy transport.
- `PaperLib.AlgebraicTopology.ModelCategory.isLevelwiseCofibrant_trivialArityTwoInt`,
  `PaperLib.AlgebraicTopology.ModelCategory.not_isProjectivelyCofibrant_trivialArityTwoInt`,
  `PaperLib.AlgebraicTopology.ModelCategory.isProjectivelyCofibrant_freeSymmetricSeq_int_arityTwo`,
  `exists_nontrivial_isLevelwiseCofibrant_and_not_isProjectivelyCofibrant`:
  strict separation between levelwise and projective cofibrancy over `ModuleCat ℤ`.

## References

* C. Berger and I. Moerdijk, *Axiomatic homotopy theory for operads*, Comment. Math. Helv. **78**
  (2003), 805–831, doi:10.1007/s00014-003-0772-y.
* P. S. Hirschhorn, *Model Categories and Their Localizations* (2003), Mathematical Surveys and
  Monographs **99**, American Mathematical Society, ISBN 0-8218-3279-4, MR1944041,
  doi:10.1090/surv/099.

## Tags

symmetric sequence, operad, model category, projective cofibration, levelwise cofibration,
relative cell complex
-/

public section

universe w w' t v u

open CategoryTheory Limits TauCeti HomotopicalAlgebra

/-! ### Homotopical classes and cofibrancy on symmetric sequences -/

namespace PaperLib.AlgebraicTopology.ModelCategory

section LevelwiseCofibrations

variable (C : Type u) [Category.{v} C] [CategoryWithCofibrations C]

/-- Levelwise cofibrations of symmetric sequences in `C`: natural transformations `α : M ⟶ N`
whose component `α.app n` at every arity `n : FiniteBijection` is a cofibration in `C`. -/
@[expose]
def symmetricSeqLevelwiseCofibrations : MorphismProperty (FiniteBijection ⥤ C) :=
  (cofibrations C).functorCategory FiniteBijection

/-- Definitional equality for `symmetricSeqLevelwiseCofibrations`. -/
lemma symmetricSeqLevelwiseCofibrations_def :
    symmetricSeqLevelwiseCofibrations C = (cofibrations C).functorCategory FiniteBijection := rfl
variable {C}

/-- A morphism of symmetric sequences is a levelwise cofibration if and only if each arity
component is a cofibration in `C`. -/
@[grind =]
lemma mem_symmetricSeqLevelwiseCofibrations_iff {M N : FiniteBijection ⥤ C} (α : M ⟶ N) :
    symmetricSeqLevelwiseCofibrations C α ↔ ∀ n : FiniteBijection, Cofibration (α.app n) := by
  simp [symmetricSeqLevelwiseCofibrations_def, MorphismProperty.functorCategory, cofibration_iff]

/-- Levelwise cofibrations respect isomorphisms whenever cofibrations in `C` do. -/
instance instRespectsIsoSymmetricSeqLevelwiseCofibrations [(cofibrations C).RespectsIso] :
    (symmetricSeqLevelwiseCofibrations C).RespectsIso where
  precomp e (_ : IsIso e) f hf n :=
    MorphismProperty.RespectsIso.precomp (cofibrations C) (e.app n) (f.app n) (hf n)
  postcomp e (_ : IsIso e) f hf n :=
    MorphismProperty.RespectsIso.postcomp (cofibrations C) (e.app n) (f.app n) (hf n)

/-- Levelwise cofibrations are stable under retracts whenever cofibrations in `C` are. -/
instance instIsStableUnderRetractsSymmetricSeqLevelwiseCofibrations
    [(cofibrations C).IsStableUnderRetracts] :
    (symmetricSeqLevelwiseCofibrations C).IsStableUnderRetracts := by
  rw [symmetricSeqLevelwiseCofibrations_def]; infer_instance

/-- Levelwise cofibrations are stable under cobase change whenever cofibrations in `C` are and `C`
has pushouts. -/
instance instIsStableUnderCobaseChangeSymmetricSeqLevelwiseCofibrations
    [(cofibrations C).IsStableUnderCobaseChange] [HasPushouts C] :
    (symmetricSeqLevelwiseCofibrations C).IsStableUnderCobaseChange := by
  rw [symmetricSeqLevelwiseCofibrations_def]; infer_instance

/-- Levelwise cofibrations are stable under colimits of shape `K` whenever cofibrations in `C` are
and `C` has colimits of shape `K`. -/
instance instIsStableUnderColimitsOfShapeSymmetricSeqLevelwiseCofibrations
    {K : Type w} [Category.{w'} K] [(cofibrations C).IsStableUnderColimitsOfShape K]
    [HasColimitsOfShape K C] :
    (symmetricSeqLevelwiseCofibrations C).IsStableUnderColimitsOfShape K := by
  rw [symmetricSeqLevelwiseCofibrations_def]; infer_instance

/-- Levelwise cofibrations are stable under `w`-small coproducts whenever cofibrations in `C` are
and `C` has `w`-small coproducts. -/
instance instIsStableUnderCoproductsSymmetricSeqLevelwiseCofibrations
    [MorphismProperty.IsStableUnderCoproducts.{w} (cofibrations C)] [HasCoproducts.{w} C] :
    MorphismProperty.IsStableUnderCoproducts.{w} (symmetricSeqLevelwiseCofibrations C) where

/-- Levelwise cofibrations are stable under transfinite compositions of shape `J` whenever
cofibrations in `C` are and `C` has iterations of shape `J`. -/
instance instIsStableUnderTransfiniteCompositionOfShapeSymmetricSeqLevelwiseCofibrations
    (J : Type w') [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    [(cofibrations C).IsStableUnderTransfiniteCompositionOfShape J] [HasIterationOfShape J C] :
    (symmetricSeqLevelwiseCofibrations C).IsStableUnderTransfiniteCompositionOfShape J := by
  rw [symmetricSeqLevelwiseCofibrations_def]; infer_instance

end LevelwiseCofibrations

section LevelwiseFibrations
variable (C : Type u) [Category.{v} C] [CategoryWithFibrations C]

/-- Levelwise fibrations of symmetric sequences in `C`: natural transformations `α : M ⟶ N`
whose component `α.app n` at every arity `n : FiniteBijection` is a fibration in `C`. -/
@[expose]
def symmetricSeqLevelwiseFibrations : MorphismProperty (FiniteBijection ⥤ C) :=
  (fibrations C).functorCategory FiniteBijection

/-- Definitional equality for `symmetricSeqLevelwiseFibrations`. -/
lemma symmetricSeqLevelwiseFibrations_def :
    symmetricSeqLevelwiseFibrations C = (fibrations C).functorCategory FiniteBijection := rfl

variable {C} in
/-- A morphism of symmetric sequences is a levelwise fibration if and only if each arity component
is a fibration in `C`. -/
@[grind =]
lemma mem_symmetricSeqLevelwiseFibrations_iff {M N : FiniteBijection ⥤ C} (α : M ⟶ N) :
    symmetricSeqLevelwiseFibrations C α ↔ ∀ n : FiniteBijection, Fibration (α.app n) := by
  simp [symmetricSeqLevelwiseFibrations_def, MorphismProperty.functorCategory, fibration_iff]

end LevelwiseFibrations

section LevelwiseWeakEquivalences
variable (C : Type u) [Category.{v} C] [CategoryWithWeakEquivalences C]

/-- Levelwise weak equivalences of symmetric sequences in `C`: natural transformations `α : M ⟶ N`
whose component `α.app n` at every arity `n : FiniteBijection` is a weak equivalence in `C`. -/
@[expose]
def symmetricSeqLevelwiseWeakEquivalences : MorphismProperty (FiniteBijection ⥤ C) :=
  (weakEquivalences C).functorCategory FiniteBijection

/-- Definitional equality for `symmetricSeqLevelwiseWeakEquivalences`. -/
lemma symmetricSeqLevelwiseWeakEquivalences_def :
    symmetricSeqLevelwiseWeakEquivalences C =
      (weakEquivalences C).functorCategory FiniteBijection := rfl

variable {C} in
/-- A morphism of symmetric sequences is a levelwise weak equivalence if and only if each arity
component is a weak equivalence in `C`. -/
@[grind =]
lemma mem_symmetricSeqLevelwiseWeakEquivalences_iff {M N : FiniteBijection ⥤ C} (α : M ⟶ N) :
    symmetricSeqLevelwiseWeakEquivalences C α ↔
      ∀ n : FiniteBijection, WeakEquivalence (α.app n) := by
  simp [symmetricSeqLevelwiseWeakEquivalences_def, MorphismProperty.functorCategory,
    weakEquivalence_iff]

end LevelwiseWeakEquivalences

section ProjectiveCofibrations
variable (C : Type u) [Category.{v} C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]

/-- Levelwise trivial fibrations of symmetric sequences in `C`: morphisms that are simultaneously
levelwise fibrations and levelwise weak equivalences. -/
@[expose]
def symmetricSeqLevelwiseTrivialFibrations : MorphismProperty (FiniteBijection ⥤ C) :=
  symmetricSeqLevelwiseFibrations C ⊓ symmetricSeqLevelwiseWeakEquivalences C

/-- Definitional equality for `symmetricSeqLevelwiseTrivialFibrations`. -/
lemma symmetricSeqLevelwiseTrivialFibrations_def :
    symmetricSeqLevelwiseTrivialFibrations C =
      (symmetricSeqLevelwiseFibrations C ⊓ symmetricSeqLevelwiseWeakEquivalences C) := rfl

/-- Levelwise trivial fibrations coincide with `(trivialFibrations C).functorCategory`. -/
lemma symmetricSeqLevelwiseTrivialFibrations_eq_functorCategory :
    symmetricSeqLevelwiseTrivialFibrations C =
      (trivialFibrations C).functorCategory FiniteBijection := by
  ext M N α
  simp [symmetricSeqLevelwiseTrivialFibrations_def, mem_symmetricSeqLevelwiseFibrations_iff,
    mem_symmetricSeqLevelwiseWeakEquivalences_iff, MorphismProperty.functorCategory,
    mem_trivialFibrations_iff, forall_and]

/-- Projective cofibrations of symmetric sequences in `C`: morphisms having the left lifting
property against all levelwise trivial fibrations. -/
@[expose]
def symmetricSeqProjectiveCofibrations : MorphismProperty (FiniteBijection ⥤ C) :=
  (symmetricSeqLevelwiseTrivialFibrations C).llp

/-- Definitional equality for `symmetricSeqProjectiveCofibrations`. -/
lemma symmetricSeqProjectiveCofibrations_def :
    symmetricSeqProjectiveCofibrations C = (symmetricSeqLevelwiseTrivialFibrations C).llp := rfl
variable {C}

/-- A morphism of symmetric sequences is a levelwise trivial fibration if and only if each arity
component is both a fibration and a weak equivalence in `C`. -/
@[grind =]
lemma mem_symmetricSeqLevelwiseTrivialFibrations_iff {M N : FiniteBijection ⥤ C} (α : M ⟶ N) :
    symmetricSeqLevelwiseTrivialFibrations C α ↔
      ∀ n : FiniteBijection, Fibration (α.app n) ∧ WeakEquivalence (α.app n) := by
  simp [symmetricSeqLevelwiseTrivialFibrations_def, mem_symmetricSeqLevelwiseFibrations_iff,
    mem_symmetricSeqLevelwiseWeakEquivalences_iff, forall_and]

/-- Characterization of `symmetricSeqLevelwiseTrivialFibrations` via `trivialFibrations C`. -/
lemma mem_symmetricSeqLevelwiseTrivialFibrations_iff_trivialFibrations
    {M N : FiniteBijection ⥤ C} (α : M ⟶ N) :
    symmetricSeqLevelwiseTrivialFibrations C α ↔
      ∀ n : FiniteBijection, trivialFibrations C (α.app n) := by
  simp [mem_symmetricSeqLevelwiseTrivialFibrations_iff, mem_trivialFibrations_iff]

/-- Characterization of `symmetricSeqProjectiveCofibrations C α` by left lifting against levelwise
trivial fibrations. -/
lemma mem_symmetricSeqProjectiveCofibrations_iff {M N : FiniteBijection ⥤ C} (α : M ⟶ N) :
    symmetricSeqProjectiveCofibrations C α ↔
      ∀ ⦃X Y : FiniteBijection ⥤ C⦄ (p : X ⟶ Y),
        symmetricSeqLevelwiseTrivialFibrations C p → HasLiftingProperty α p := Iff.rfl

/-- Projective cofibrations of symmetric sequences form a multiplicative morphism class. -/
instance instIsMultiplicativeSymmetricSeqProjectiveCofibrations :
    (symmetricSeqProjectiveCofibrations C).IsMultiplicative := by
  rw [symmetricSeqProjectiveCofibrations_def]; infer_instance

/-- Projective cofibrations of symmetric sequences are stable under retracts. -/
instance instIsStableUnderRetractsSymmetricSeqProjectiveCofibrations :
    (symmetricSeqProjectiveCofibrations C).IsStableUnderRetracts := by
  rw [symmetricSeqProjectiveCofibrations_def]; infer_instance

/-- Projective cofibrations of symmetric sequences are stable under cobase change. -/
instance instIsStableUnderCobaseChangeSymmetricSeqProjectiveCofibrations :
    (symmetricSeqProjectiveCofibrations C).IsStableUnderCobaseChange := by
  rw [symmetricSeqProjectiveCofibrations_def]; infer_instance

/-- Projective cofibrations of symmetric sequences are stable under `w`-small coproducts. -/
instance instIsStableUnderCoproductsSymmetricSeqProjectiveCofibrations :
    MorphismProperty.IsStableUnderCoproducts.{w} (symmetricSeqProjectiveCofibrations C) where
  isStableUnderCoproductsOfShape J := by
    rw [symmetricSeqProjectiveCofibrations_def]
    exact MorphismProperty.llp_isStableUnderCoproductsOfShape _ J

/-- Projective cofibrations of symmetric sequences are stable under transfinite compositions of
shape `J`. -/
instance instIsStableUnderTransfiniteCompositionOfShapeSymmetricSeqProjectiveCofibrations
    (J : Type w') [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] :
    (symmetricSeqProjectiveCofibrations C).IsStableUnderTransfiniteCompositionOfShape J := by
  rw [symmetricSeqProjectiveCofibrations_def]; infer_instance

end ProjectiveCofibrations

section ObjectPredicates

variable {C : Type u} [Category.{v} C] [HasInitial C]

/-- A symmetric sequence `M : FiniteBijection ⥤ C` is levelwise cofibrant if `M.obj n` is cofibrant
in `C` at every arity `n : FiniteBijection`. -/
@[expose]
def IsLevelwiseCofibrant [CategoryWithCofibrations C] (M : FiniteBijection ⥤ C) : Prop :=
  ∀ n : FiniteBijection, IsCofibrant (M.obj n)

/-- Definitional equality for `IsLevelwiseCofibrant`. -/
lemma isLevelwiseCofibrant_def [CategoryWithCofibrations C] (M : FiniteBijection ⥤ C) :
    IsLevelwiseCofibrant M = ∀ n : FiniteBijection, IsCofibrant (M.obj n) := rfl

/-- A symmetric sequence is levelwise cofibrant if and only if every arity component is cofibrant
in `C`. -/
@[grind =]
lemma isLevelwiseCofibrant_iff [CategoryWithCofibrations C] {M : FiniteBijection ⥤ C} :
    IsLevelwiseCofibrant M ↔ ∀ n : FiniteBijection, IsCofibrant (M.obj n) := Iff.rfl

/-- When `cofibrations C` respects isomorphisms, a symmetric sequence `M` is levelwise cofibrant if
and only if the canonical map `initial.to M : ⊥_ (FiniteBijection ⥤ C) ⟶ M` is a levelwise
cofibration. -/
theorem isLevelwiseCofibrant_iff_initial_to [CategoryWithCofibrations C]
    [(cofibrations C).RespectsIso] (M : FiniteBijection ⥤ C) :
    IsLevelwiseCofibrant M ↔ symmetricSeqLevelwiseCofibrations C (initial.to M) := by
  simp only [isLevelwiseCofibrant_iff, mem_symmetricSeqLevelwiseCofibrations_iff]
  exact forall_congr' fun n ↦ isCofibrant_iff_of_isInitial ((initial.to M).app n)
    (initialIsInitial.isInitialObj ((evaluation FiniteBijection C).obj n))

/-- Levelwise cofibrancy is invariant under natural isomorphism when `cofibrations C` respects
isomorphisms. -/
lemma isLevelwiseCofibrant_congr [CategoryWithCofibrations C] [(cofibrations C).RespectsIso]
    {M N : FiniteBijection ⥤ C} (e : M ≅ N) :
    IsLevelwiseCofibrant M ↔ IsLevelwiseCofibrant N := by
  rw [isLevelwiseCofibrant_iff_initial_to, isLevelwiseCofibrant_iff_initial_to,
    ← initial.hom_ext (initial.to M ≫ e.hom) (initial.to N),
    (symmetricSeqLevelwiseCofibrations C).cancel_right_of_respectsIso]

/-- A symmetric sequence `M : FiniteBijection ⥤ C` is projectively cofibrant if the canonical
morphism `initial.to M : ⊥_ (FiniteBijection ⥤ C) ⟶ M` is a projective cofibration. -/
@[expose]
def IsProjectivelyCofibrant [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    (M : FiniteBijection ⥤ C) : Prop :=
  symmetricSeqProjectiveCofibrations C (initial.to M)

/-- Definitional equality for `IsProjectivelyCofibrant`. -/
lemma isProjectivelyCofibrant_def [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    (M : FiniteBijection ⥤ C) :
    IsProjectivelyCofibrant M = symmetricSeqProjectiveCofibrations C (initial.to M) := rfl

/-- A symmetric sequence is projectively cofibrant if and only if `initial.to M` is a projective
cofibration. -/
@[simp, grind =]
lemma isProjectivelyCofibrant_iff [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    {M : FiniteBijection ⥤ C} :
    IsProjectivelyCofibrant M ↔ symmetricSeqProjectiveCofibrations C (initial.to M) := Iff.rfl

/-- Characterization of projective cofibrancy using any initial symmetric sequence `A`. -/
lemma isProjectivelyCofibrant_iff_of_isInitial [CategoryWithFibrations C]
    [CategoryWithWeakEquivalences C] {A M : FiniteBijection ⥤ C} (i : A ⟶ M) (hA : IsInitial A) :
    IsProjectivelyCofibrant M ↔ symmetricSeqProjectiveCofibrations C i :=
  (symmetricSeqProjectiveCofibrations C).arrow_mk_iso_iff
    (Arrow.isoMk (IsInitial.uniqueUpToIso initialIsInitial hA) (Iso.refl M))

/-- Projective cofibrancy is invariant under isomorphism of symmetric sequences. -/
lemma isProjectivelyCofibrant_congr [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    {M N : FiniteBijection ⥤ C} (e : M ≅ N) :
    IsProjectivelyCofibrant M ↔ IsProjectivelyCofibrant N := by
  rw [isProjectivelyCofibrant_iff, isProjectivelyCofibrant_iff,
    ← initial.hom_ext (initial.to M ≫ e.hom) (initial.to N),
    (symmetricSeqProjectiveCofibrations C).cancel_right_of_respectsIso]

end ObjectPredicates

/-! ### Finite hom-types in `FiniteBijection` and the free symmetric sequence adjunction -/

section FiniteBijectionHom

/-- Morphisms `n ⟶ m` in `FiniteBijection` correspond bijectively to equivalences
`Fin n.len ≃ Fin m.len`. -/
@[expose]
def finiteBijectionHomEquiv (n m : FiniteBijection) : (n ⟶ m) ≃ (Fin n.len ≃ Fin m.len) where
  toFun f := f.toEquiv
  invFun e := ⟨e⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equality for
`PaperLib.AlgebraicTopology.ModelCategory.finiteBijectionHomEquiv`. -/
lemma finiteBijectionHomEquiv_def (n m : FiniteBijection) :
    finiteBijectionHomEquiv n m =
      ⟨FiniteBijection.Hom.toEquiv, FiniteBijection.Hom.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Applying `finiteBijectionHomEquiv n m` to a morphism `f : n ⟶ m` extracts its underlying
bijection `f.toEquiv`. -/
@[simp, grind =]
lemma finiteBijectionHomEquiv_apply {n m : FiniteBijection} (f : n ⟶ m) :
    finiteBijectionHomEquiv n m f = f.toEquiv := rfl

/-- Applying `(finiteBijectionHomEquiv n m).symm` to an equivalence `e : Fin n.len ≃ Fin m.len`
packages it as `FiniteBijection.Hom.mk e`. -/
@[simp, grind =]
lemma finiteBijectionHomEquiv_symm_apply {n m : FiniteBijection} (e : Fin n.len ≃ Fin m.len) :
    (finiteBijectionHomEquiv n m).symm e = ⟨e⟩ := rfl

/-- Decidable equality on objects of `FiniteBijection` via their underlying lengths. -/
scoped instance instDecidableEqFiniteBijection : DecidableEq FiniteBijection := fun n m ↦
  decidable_of_iff (n.len = m.len) FiniteBijection.ext_iff.symm

/-- Decidable equality on morphisms `n ⟶ m` in `FiniteBijection`. -/
scoped instance instDecidableEqFiniteBijectionHom (n m : FiniteBijection) : DecidableEq (n ⟶ m) :=
  (finiteBijectionHomEquiv n m).decidableEq

/-- Every hom-type `n ⟶ m` in `FiniteBijection` is finite via `Fin n.len ≃ Fin m.len`. -/
scoped instance instFintypeFiniteBijectionHom (n m : FiniteBijection) : Fintype (n ⟶ m) :=
  Fintype.ofEquiv (Fin n.len ≃ Fin m.len) (finiteBijectionHomEquiv n m).symm

/-- Distinct objects in `FiniteBijection` have empty hom-type between them. -/
lemma isEmpty_finiteBijection_hom_of_ne {n m : FiniteBijection} (h : n ≠ m) : IsEmpty (n ⟶ m) :=
  ⟨fun σ ↦ h (FiniteBijection.eq_of_hom σ)⟩

end FiniteBijectionHom

section FreeSymmetricSeq

variable {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]

/-- The free symmetric sequence functor at arity `n : FiniteBijection`, sending `X : C` to the
symmetric sequence `m ↦ ∐ (_ : n ⟶ m), X` with postcomposition action on summands and acting on
morphisms `f : X ⟶ Y` via `Limits.Sigma.map`. -/
@[expose]
noncomputable def freeSymmetricSeq (n : FiniteBijection) : C ⥤ (FiniteBijection ⥤ C) where
  obj X :=
    { obj m := ∐ fun (_ : n ⟶ m) ↦ X
      map {m k} τ := Sigma.desc fun (σ : n ⟶ m) ↦ Sigma.ι (fun (_ : n ⟶ k) ↦ X) (σ ≫ τ)
      map_id m := Sigma.hom_ext _ _ fun σ ↦ by simp
      map_comp τ₁ τ₂ := Sigma.hom_ext _ _ fun σ ↦ by simp }
  map f :=
    { app m := Limits.Sigma.map fun (_ : n ⟶ m) ↦ f
      naturality _ _ τ := Sigma.hom_ext _ _ fun σ ↦ by simp }
  map_id X := NatTrans.ext <| funext fun m ↦ Sigma.hom_ext _ _ fun σ ↦ by simp
  map_comp f g := NatTrans.ext <| funext fun m ↦ Sigma.hom_ext _ _ fun σ ↦ by simp

/-- Value of `(freeSymmetricSeq n).obj X` at arity `m : FiniteBijection`. -/
@[simp, grind =]
lemma freeSymmetricSeq_obj_obj (n : FiniteBijection) (X : C) (m : FiniteBijection) :
    ((freeSymmetricSeq n).obj X).obj m = ∐ fun (_ : n ⟶ m) ↦ X := rfl

/-- Action of `(freeSymmetricSeq n).obj X` on a morphism `τ : m ⟶ k` in `FiniteBijection`. -/
lemma freeSymmetricSeq_obj_map (n : FiniteBijection) (X : C) {m k : FiniteBijection} (τ : m ⟶ k) :
    ((freeSymmetricSeq n).obj X).map τ =
      Sigma.desc fun (σ : n ⟶ m) ↦ Sigma.ι (fun (_ : n ⟶ k) ↦ X) (σ ≫ τ) := rfl

/-- Postcomposition action of `((freeSymmetricSeq n).obj X).map τ` on the `σ`-summand inclusion. -/
@[reassoc (attr := simp), grind =]
lemma ι_freeSymmetricSeq_obj_map (n : FiniteBijection) (X : C) {m k : FiniteBijection}
    (τ : m ⟶ k) (σ : n ⟶ m) :
    Sigma.ι (fun (_ : n ⟶ m) ↦ X) σ ≫ ((freeSymmetricSeq n).obj X).map τ =
      Sigma.ι (fun (_ : n ⟶ k) ↦ X) (σ ≫ τ) := by
  dsimp only [freeSymmetricSeq_obj_obj]; simp [freeSymmetricSeq_obj_map]

/-- Level-`m` component of `(freeSymmetricSeq n).map f` as `Limits.Sigma.map`. -/
lemma freeSymmetricSeq_map_app (n : FiniteBijection) {X Y : C} (f : X ⟶ Y) (m : FiniteBijection) :
    ((freeSymmetricSeq n).map f).app m = Limits.Sigma.map fun (_ : n ⟶ m) ↦ f := rfl

/-- Commutation of `(freeSymmetricSeq n).map f` with coproduct summand inclusions at arity `m`. -/
@[reassoc (attr := simp), grind =]
lemma ι_freeSymmetricSeq_map_app (n : FiniteBijection) {X Y : C} (f : X ⟶ Y)
    (m : FiniteBijection) (σ : n ⟶ m) :
    Sigma.ι (fun (_ : n ⟶ m) ↦ X) σ ≫ ((freeSymmetricSeq n).map f).app m =
      f ≫ Sigma.ι (fun (_ : n ⟶ m) ↦ Y) σ := by
  dsimp only [freeSymmetricSeq_obj_obj]; simp [freeSymmetricSeq_map_app]

/-- Outside arity `n`, the value `((freeSymmetricSeq n).obj X).obj m` is an initial object in `C`
because `n ⟶ m` is empty when `m ≠ n`. -/
noncomputable def isInitialFreeSymmetricSeqObjOfNe (n : FiniteBijection) (X : C)
    {m : FiniteBijection} (hm : m ≠ n) :
    IsInitial (((freeSymmetricSeq n).obj X).obj m) :=
  IsInitial.ofUniqueHom
    (fun _ ↦ Sigma.desc fun σ ↦ (hm (FiniteBijection.eq_of_hom σ).symm).elim)
    (fun _ _ ↦ Sigma.hom_ext _ _ fun σ ↦ (hm (FiniteBijection.eq_of_hom σ).symm).elim)

/-- The free symmetric sequence functor at arity `n` is left adjoint to evaluation at `n`. -/
@[expose]
noncomputable def freeSymmetricSeqAdj (n : FiniteBijection) :
    freeSymmetricSeq (C := C) n ⊣ (evaluation FiniteBijection C).obj n :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app X := Sigma.ι (fun (_ : n ⟶ n) ↦ X) (𝟙 n)
          naturality _ _ f := (ι_freeSymmetricSeq_map_app n f n (𝟙 n)).symm }
      counit :=
        { app M :=
            { app m := Sigma.desc fun (σ : n ⟶ m) ↦ M.map σ
              naturality _ _ τ := by
                dsimp only [Functor.comp_obj, evaluation_obj_obj, Functor.id_obj,
                  freeSymmetricSeq_obj_obj]
                exact Sigma.hom_ext _ _ fun σ ↦ by simp [freeSymmetricSeq_obj_map] }
          naturality M N α := NatTrans.ext <| funext fun m ↦ by
            dsimp only [Functor.comp_obj, evaluation_obj_obj, Functor.id_obj, NatTrans.comp_app,
              Functor.comp_map, evaluation_obj_map, Functor.id_map, freeSymmetricSeq_obj_obj]
            exact Sigma.hom_ext _ _ fun σ ↦ by simp [freeSymmetricSeq_map_app] }
      left_triangle := NatTrans.ext <| funext fun X ↦ NatTrans.ext <| funext fun m ↦ by
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, Category.id_comp, NatTrans.id_app, Functor.comp_obj,
          evaluation_obj_obj, freeSymmetricSeq_obj_obj]
        exact Sigma.hom_ext _ _ fun σ ↦ by simp [freeSymmetricSeq_map_app, freeSymmetricSeq_obj_map]
      right_triangle := NatTrans.ext <| funext fun M ↦ by simp }

/-- Unit component of `freeSymmetricSeqAdj n` at `X : C` via the identity-bijection summand. -/
@[simp, grind =]
lemma freeSymmetricSeqAdj_unit_app (n : FiniteBijection) (X : C) :
    (freeSymmetricSeqAdj (C := C) n).unit.app X = Sigma.ι (fun (_ : n ⟶ n) ↦ X) (𝟙 n) := rfl

/-- Level-`m` counit component of `freeSymmetricSeqAdj n` on `M : FiniteBijection ⥤ C`. -/
lemma freeSymmetricSeqAdj_counit_app_app (n : FiniteBijection) (M : FiniteBijection ⥤ C)
    (m : FiniteBijection) :
    ((freeSymmetricSeqAdj n).counit.app M).app m = Sigma.desc fun (σ : n ⟶ m) ↦ M.map σ := rfl

/-- Restriction of the counit of `freeSymmetricSeqAdj n` along the `σ`-summand inclusion. -/
@[simp, reassoc, grind =]
lemma ι_freeSymmetricSeqAdj_counit_app_app (n : FiniteBijection) (M : FiniteBijection ⥤ C)
    (m : FiniteBijection) (σ : n ⟶ m) :
    Sigma.ι (fun (_ : n ⟶ m) ↦ M.obj n) σ ≫ ((freeSymmetricSeqAdj n).counit.app M).app m =
      M.map σ := by
  dsimp only [Functor.comp_obj, evaluation_obj_obj, Functor.id_obj, freeSymmetricSeq_obj_obj]
  simp [freeSymmetricSeqAdj_counit_app_app]

end FreeSymmetricSeq

/-! ### Free generators and cellular projective-implies-levelwise cofibrancy -/

section FreeGenerators

variable {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]

/-- By adjunction `freeSymmetricSeqAdj n`, `freeSymmetricSeq n` sends every morphism in
`(trivialFibrations C).llp` to a projective cofibration of symmetric sequences. -/
theorem freeSymmetricSeq_map_mem_projectiveCofibrations [CategoryWithFibrations C]
    [CategoryWithWeakEquivalences C] (n : FiniteBijection) {A B : C} {i : A ⟶ B}
    (hi : (trivialFibrations C).llp i) :
    symmetricSeqProjectiveCofibrations C ((freeSymmetricSeq n).map i) :=
  (freeSymmetricSeqAdj (C := C) n).strictMap_llp_le_llp
    (fun _ _ p hp ↦ (mem_symmetricSeqLevelwiseTrivialFibrations_iff_trivialFibrations p).mp hp n)
    _ (MorphismProperty.map_mem_strictMap _ _ i hi)

/-- In any category where `(cofibrations C, trivialFibrations C)` forms a weak factorization system
(in particular, in any `ModelCategory C`), `freeSymmetricSeq n` sends cofibrations in `C` to
projective cofibrations. -/
theorem freeSymmetricSeq_map_mem_projectiveCofibrations_of_cofibration
    [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [MorphismProperty.IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    (n : FiniteBijection) {A B : C} (i : A ⟶ B) [Cofibration i] :
    symmetricSeqProjectiveCofibrations C ((freeSymmetricSeq n).map i) :=
  freeSymmetricSeq_map_mem_projectiveCofibrations n
    ((trivialFibrations_llp (C := C)).symm ▸ mem_cofibrations i)

/-- If `initial.to X` has the left lifting property against `trivialFibrations C`, then the free
symmetric sequence `(freeSymmetricSeq n).obj X` is projectively cofibrant. -/
theorem isProjectivelyCofibrant_freeSymmetricSeq_obj_of_llp [CategoryWithFibrations C]
    [CategoryWithWeakEquivalences C] (n : FiniteBijection) {X : C}
    (hX : (trivialFibrations C).llp (initial.to X)) :
    IsProjectivelyCofibrant ((freeSymmetricSeq n).obj X) := by
  have := (freeSymmetricSeqAdj (C := C) n).isLeftAdjoint
  rw [isProjectivelyCofibrant_iff_of_isInitial ((freeSymmetricSeq n).map (initial.to X))
    (initialIsInitial.isInitialObj (freeSymmetricSeq n))]
  exact freeSymmetricSeq_map_mem_projectiveCofibrations n hX

/-- When `(cofibrations C, trivialFibrations C)` forms a weak factorization system (in particular,
in any `ModelCategory C`), `(freeSymmetricSeq n).obj X` is projectively cofibrant whenever `X` is
cofibrant in `C`. -/
theorem isProjectivelyCofibrant_freeSymmetricSeq_obj
    [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [MorphismProperty.IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    (n : FiniteBijection) {X : C} (hX : IsCofibrant X) :
    IsProjectivelyCofibrant ((freeSymmetricSeq n).obj X) :=
  isProjectivelyCofibrant_freeSymmetricSeq_obj_of_llp n
    ((trivialFibrations_llp (C := C)).symm ▸ hX.mem)

/-- If `cofibrations C` is stable under finite coproducts, then `freeSymmetricSeq n` sends every
cofibration in `C` to a levelwise cofibration of symmetric sequences. -/
theorem freeSymmetricSeq_map_mem_levelwiseCofibrations [CategoryWithCofibrations C]
    [hFin : ∀ (J : Type) [Finite J], (cofibrations C).IsStableUnderCoproductsOfShape J]
    (n : FiniteBijection) {A B : C} (i : A ⟶ B) [hi : Cofibration i] :
    symmetricSeqLevelwiseCofibrations C ((freeSymmetricSeq n).map i) := by
  rw [mem_symmetricSeqLevelwiseCofibrations_iff]; intro m
  rw [cofibration_iff]; dsimp only [freeSymmetricSeq_obj_obj]; rw [freeSymmetricSeq_map_app]
  have := hFin (n ⟶ m)
  exact MorphismProperty.colimMap _ fun ⟨_⟩ ↦ hi.mem

/-- If `cofibrations C` respects isomorphisms and is stable under finite coproducts, then
`(freeSymmetricSeq n).obj X` is levelwise cofibrant whenever `X` is cofibrant in `C`. -/
theorem isLevelwiseCofibrant_freeSymmetricSeq_obj [CategoryWithCofibrations C]
    [(cofibrations C).RespectsIso]
    [hFin : ∀ (J : Type) [Finite J], (cofibrations C).IsStableUnderCoproductsOfShape J]
    (n : FiniteBijection) {X : C} (hX : IsCofibrant X) :
    IsLevelwiseCofibrant ((freeSymmetricSeq n).obj X) := by
  rw [isLevelwiseCofibrant_iff_initial_to]
  have := (freeSymmetricSeqAdj (C := C) n).isLeftAdjoint
  have hInit : IsInitial ((freeSymmetricSeq n).obj (⊥_ C)) :=
    initialIsInitial.isInitialObj (freeSymmetricSeq n)
  rw [← initial.hom_ext ((IsInitial.uniqueUpToIso initialIsInitial hInit).hom ≫
      (freeSymmetricSeq n).map (initial.to X)) (initial.to ((freeSymmetricSeq n).obj X)),
    (symmetricSeqLevelwiseCofibrations C).cancel_left_of_respectsIso]
  exact @freeSymmetricSeq_map_mem_levelwiseCofibrations C _ _ _ hFin n _ _ (initial.to X) hX

end FreeGenerators

section CellularCofibrancy

variable {C : Type u} [Category.{v} C]
  {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {α : J → Type t} (n : (j : J) → α j → FiniteBijection)
  {A B : (j : J) → α j → C} (g : (j : J) → (k : α j) → A j k ⟶ B j k)

/-- Every retract of a relative cell complex in `FiniteBijection ⥤ C` built from free symmetric
sequence cells `(freeSymmetricSeq (n j k)).map (g j k)` with `g j k ∈ (trivialFibrations C).llp`
is a projective cofibration. -/
theorem retract_relativeCellComplex_freeSymmetricSeq_mem_projectiveCofibrations
    [HasFiniteCoproducts C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    {M₀ M₁ N₀ N₁ : FiniteBijection ⥤ C} {f : M₀ ⟶ M₁} {f' : N₀ ⟶ N₁}
    (r : RetractArrow f' f)
    (c : RelativeCellComplex.{w} (fun j k ↦ (freeSymmetricSeq (n j k)).map (g j k)) f)
    (hg : ∀ (j : J) (k : α j), (trivialFibrations C).llp (g j k)) :
    symmetricSeqProjectiveCofibrations C f' :=
  MorphismProperty.of_retract r <|
    (symmetricSeqProjectiveCofibrations C).transfiniteCompositionsOfShape_le J f <|
      MorphismProperty.transfiniteCompositionsOfShape_monotone J
        ((MorphismProperty.pushouts_monotone
          (symmetricSeqProjectiveCofibrations C).coproducts_le).trans
          (symmetricSeqProjectiveCofibrations C).pushouts_le) f
        (c.transfiniteCompositionOfShape' (I := symmetricSeqProjectiveCofibrations C) fun s ↦
          freeSymmetricSeq_map_mem_projectiveCofibrations (n s.j s.i) (hg s.j s.i)).mem

/-- Cellular projective-implies-levelwise cofibrations: when `cofibrations C` is closed under
retracts, cobase change, `w`-small coproducts, and transfinite compositions of shape `J`, every
retract of a relative cell complex in `FiniteBijection ⥤ C` built from free symmetric sequence cells
`(freeSymmetricSeq (n j k)).map (g j k)` with `Cofibration (g j k)` is a levelwise cofibration. -/
theorem retract_relativeCellComplex_freeSymmetricSeq_mem_levelwiseCofibrations
    [HasFiniteCoproducts C] [HasCoproducts.{w} C] [HasPushouts C] [HasIterationOfShape J C]
    [CategoryWithCofibrations C] [(cofibrations C).IsStableUnderRetracts]
    [(cofibrations C).IsStableUnderCobaseChange]
    [MorphismProperty.IsStableUnderCoproducts.{w} (cofibrations C)]
    [(cofibrations C).IsStableUnderTransfiniteCompositionOfShape J]
    {M₀ M₁ N₀ N₁ : FiniteBijection ⥤ C} {f : M₀ ⟶ M₁} {f' : N₀ ⟶ N₁}
    (r : RetractArrow f' f)
    (c : RelativeCellComplex.{w} (fun j k ↦ (freeSymmetricSeq (n j k)).map (g j k)) f)
    (hg : ∀ (j : J) (k : α j), Cofibration (g j k)) :
    symmetricSeqLevelwiseCofibrations C f' := by
  have hFin (K : Type) [Finite K] : (cofibrations C).IsStableUnderCoproductsOfShape K := by
    change (cofibrations C).IsStableUnderColimitsOfShape (Discrete K)
    rw [MorphismProperty.isStableUnderColimitsOfShape_iff_colimitsOfShape_le,
      ← (cofibrations C).colimitsOfShape_eq_of_equivalence (Discrete.equivalence Equiv.ulift.{w})]
    exact MorphismProperty.colimitsOfShape_le (W := cofibrations C) (J := Discrete (ULift.{w} K))
  exact MorphismProperty.of_retract r <|
    (symmetricSeqLevelwiseCofibrations C).transfiniteCompositionsOfShape_le J f <|
      MorphismProperty.transfiniteCompositionsOfShape_monotone J
        ((MorphismProperty.pushouts_monotone
          (MorphismProperty.coproducts_le.{w} (symmetricSeqLevelwiseCofibrations C))).trans
          (symmetricSeqLevelwiseCofibrations C).pushouts_le) f
        (c.transfiniteCompositionOfShape' (I := symmetricSeqLevelwiseCofibrations C) fun s ↦
          @freeSymmetricSeq_map_mem_levelwiseCofibrations C _ _ _ hFin (n s.j s.i) _ _
            (g s.j s.i) (hg s.j s.i)).mem

private noncomputable def retractArrowInitialTo {D : Type*} [Category* D] [HasInitial D] {N M : D}
    (r : Retract N M) : RetractArrow (initial.to N) (initial.to M) where
  i := Arrow.homMk (𝟙 (⊥_ D)) r.i (initial.hom_ext _ _)
  r := Arrow.homMk (𝟙 (⊥_ D)) r.r (initial.hom_ext _ _)

/-- Any retract `N` of a cellular symmetric sequence `M` built over `⊥_ (FiniteBijection ⥤ C)` from
free cells `(freeSymmetricSeq (n j k)).map (g j k)` with `g j k ∈ (trivialFibrations C).llp` is
projectively cofibrant. -/
theorem isProjectivelyCofibrant_of_retract_relativeCellComplex
    [HasFiniteCoproducts C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    {M N : FiniteBijection ⥤ C} (r : Retract N M)
    (c : RelativeCellComplex.{w} (fun j k ↦ (freeSymmetricSeq (n j k)).map (g j k)) (initial.to M))
    (hg : ∀ (j : J) (k : α j), (trivialFibrations C).llp (g j k)) :
    IsProjectivelyCofibrant N :=
  retract_relativeCellComplex_freeSymmetricSeq_mem_projectiveCofibrations n g
    (retractArrowInitialTo r) c hg

/-- Any retract `N` of a cellular symmetric sequence `M` built over `⊥_ (FiniteBijection ⥤ C)` from
free cells `(freeSymmetricSeq (n j k)).map (g j k)` with `Cofibration (g j k)` is levelwise
cofibrant when `cofibrations C` satisfies the standard cellular closure properties. -/
theorem isLevelwiseCofibrant_of_retract_relativeCellComplex
    [HasFiniteCoproducts C] [HasCoproducts.{w} C] [HasPushouts C] [HasIterationOfShape J C]
    [CategoryWithCofibrations C] [(cofibrations C).IsStableUnderRetracts]
    [(cofibrations C).IsStableUnderCobaseChange]
    [MorphismProperty.IsStableUnderCoproducts.{w} (cofibrations C)]
    [(cofibrations C).IsStableUnderTransfiniteCompositionOfShape J]
    {M N : FiniteBijection ⥤ C} (r : Retract N M)
    (c : RelativeCellComplex.{w} (fun j k ↦ (freeSymmetricSeq (n j k)).map (g j k)) (initial.to M))
    (hg : ∀ (j : J) (k : α j), Cofibration (g j k)) :
    IsLevelwiseCofibrant N :=
  (isLevelwiseCofibrant_iff_initial_to N).mpr <|
    retract_relativeCellComplex_freeSymmetricSeq_mem_levelwiseCofibrations n g
      (retractArrowInitialTo r) c hg

/-- When `(cofibrations C, trivialFibrations C)` forms a weak factorization system (in particular,
in any `ModelCategory C` with `HasCoproducts.{w} C` and `HasIterationOfShape J C`), any retract `N`
of a cellular symmetric sequence `M` built over `⊥_ (FiniteBijection ⥤ C)` from free cofibration
cells is simultaneously projectively cofibrant and levelwise cofibrant. -/
theorem isProjectivelyCofibrant_and_isLevelwiseCofibrant_of_retract_relativeCellComplex
    [HasFiniteCoproducts C] [HasCoproducts.{w} C] [HasPushouts C] [HasIterationOfShape J C]
    [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [MorphismProperty.IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    {M N : FiniteBijection ⥤ C} (r : Retract N M)
    (c : RelativeCellComplex.{w} (fun j k ↦ (freeSymmetricSeq (n j k)).map (g j k)) (initial.to M))
    (hg : ∀ (j : J) (k : α j), Cofibration (g j k)) :
    IsProjectivelyCofibrant N ∧ IsLevelwiseCofibrant N := by
  have : (cofibrations C).IsStableUnderRetracts := by rw [← trivialFibrations_llp]; infer_instance
  have : MorphismProperty.IsStableUnderCoproducts.{w} (cofibrations C) := ⟨inferInstance⟩
  have : (cofibrations C).IsStableUnderTransfiniteCompositionOfShape J := by
    rw [← trivialFibrations_llp]; infer_instance
  exact ⟨isProjectivelyCofibrant_of_retract_relativeCellComplex n g r c fun j k ↦
      (trivialFibrations_llp (C := C)).symm ▸ (hg j k).mem,
    isLevelwiseCofibrant_of_retract_relativeCellComplex n g r c hg⟩

end CellularCofibrancy

/-! ### Strict separation of projective and levelwise cofibrancy over `ℤ` -/

private lemma llp_epimorphisms_initial_to_iff_projective {C : Type u} [Category.{v} C]
    [HasInitial C] (P : C) :
    (MorphismProperty.epimorphisms C).llp (initial.to P) ↔ Projective P := by
  refine ⟨fun h ↦ Projective.mk fun f e he ↦ ?_, fun hP X Y e he ↦ ⟨fun sq ↦ ?_⟩⟩
  · have sq : CommSq (initial.to _) (initial.to P) e f := ⟨initial.hom_ext _ _⟩
    have := h e he
    exact ⟨sq.lift, sq.fac_right⟩
  · exact CommSq.HasLift.mk'
      { l := Projective.factorThru _ e
        fac_left := initial.hom_ext _ _
        fac_right := Projective.factorThru_comp _ e }

/-! Scoped projective model structure on `ModuleCat.{0} ℤ` with `cofibrations = epimorphisms.llp`,
`fibrations = epimorphisms`, and `weakEquivalences = ⊤`. Kept `scoped` so importing this module
does not install global `ModelCategory` instances on `ModuleCat ℤ`. -/
namespace ModuleCatIntProjective

/-- Cofibrations on `ModuleCat.{0} ℤ` given by morphisms with the left lifting property against
epimorphisms. -/
@[instance_reducible]
scoped instance instCategoryWithCofibrationsModuleCatInt :
    CategoryWithCofibrations (ModuleCat.{0} ℤ) where
  cofibrations := (MorphismProperty.epimorphisms (ModuleCat.{0} ℤ)).llp

/-- Fibrations on `ModuleCat.{0} ℤ` given by epimorphisms (surjective `ℤ`-linear maps). -/
@[instance_reducible]
scoped instance instCategoryWithFibrationsModuleCatInt :
    CategoryWithFibrations (ModuleCat.{0} ℤ) where
  fibrations := MorphismProperty.epimorphisms (ModuleCat.{0} ℤ)

/-- Weak equivalences on `ModuleCat.{0} ℤ` given by all morphisms (`⊤`). -/
@[instance_reducible]
scoped instance instCategoryWithWeakEquivalencesModuleCatInt :
    CategoryWithWeakEquivalences (ModuleCat.{0} ℤ) where
  weakEquivalences := ⊤

private lemma cofibrations_moduleCatInt_eq :
    cofibrations (ModuleCat.{0} ℤ) = (MorphismProperty.epimorphisms (ModuleCat.{0} ℤ)).llp := rfl

private lemma fibrations_moduleCatInt_eq :
    fibrations (ModuleCat.{0} ℤ) = MorphismProperty.epimorphisms (ModuleCat.{0} ℤ) := rfl

private lemma weakEquivalences_moduleCatInt_eq : weakEquivalences (ModuleCat.{0} ℤ) = ⊤ := rfl

private lemma hasFactorization_llp_epimorphisms_moduleCatInt :
    MorphismProperty.HasFactorization
      (MorphismProperty.epimorphisms (ModuleCat.{0} ℤ)).llp
      (MorphismProperty.epimorphisms (ModuleCat.{0} ℤ)) where
  nonempty_mapFactorizationData {X Y} f := by
    let P : ModuleCat.{0} ℤ := Projective.over Y
    let π : P ⟶ Y := Projective.π Y
    have hi : (MorphismProperty.epimorphisms (ModuleCat.{0} ℤ)).llp (coprod.inl : X ⟶ X ⨿ P) :=
      MorphismProperty.of_isPushout
        ((IsPushout.of_isColimit_binaryCofan_of_isInitial
          (colimit.isColimit (pair X P)) initialIsInitial).flip)
        ((llp_epimorphisms_initial_to_iff_projective P).mpr inferInstance)
    have hp : Epi (coprod.desc f π) := epi_of_epi_fac (coprod.inr_desc f π)
    exact ⟨{ Z := X ⨿ P, i := coprod.inl, p := coprod.desc f π, hi := hi, hp := hp }⟩

/-- `ModuleCat.{0} ℤ` with `(epimorphisms.llp, epimorphisms, ⊤)` is a closed model category. -/
@[instance_reducible]
scoped instance instModelCategoryModuleCatInt : ModelCategory (ModuleCat.{0} ℤ) where
  cm2 := by rw [weakEquivalences_moduleCatInt_eq]; infer_instance
  cm3a := ⟨fun _ _ ↦ by simp [weakEquivalences_moduleCatInt_eq]⟩
  cm3b := by rw [fibrations_moduleCatInt_eq]; infer_instance
  cm3c := by rw [cofibrations_moduleCatInt_eq]; infer_instance
  cm4a _ p hi _ hp := by
    have hi' := hi.mem; have hp' := hp.mem
    rw [cofibrations_moduleCatInt_eq] at hi'; rw [fibrations_moduleCatInt_eq] at hp'
    exact hi' p hp'
  cm4b _ p hi hp _ := by
    have hi' := hi.mem; have hp' := hp.mem
    rw [cofibrations_moduleCatInt_eq] at hi'; rw [fibrations_moduleCatInt_eq] at hp'
    exact hi' p hp'
  cm5a := by
    have hEq : trivialCofibrations (ModuleCat.{0} ℤ) =
        (MorphismProperty.epimorphisms (ModuleCat.{0} ℤ)).llp := by
      ext _ _ g
      simp [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff,
        cofibrations_moduleCatInt_eq, weakEquivalences_moduleCatInt_eq]
    rw [hEq, fibrations_moduleCatInt_eq]
    exact hasFactorization_llp_epimorphisms_moduleCatInt
  cm5b := by
    have hEq : trivialFibrations (ModuleCat.{0} ℤ) =
        MorphismProperty.epimorphisms (ModuleCat.{0} ℤ) := by
      ext _ _ g
      simp [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff,
        fibrations_moduleCatInt_eq, weakEquivalences_moduleCatInt_eq]
    rw [cofibrations_moduleCatInt_eq, hEq]
    exact hasFactorization_llp_epimorphisms_moduleCatInt

end ModuleCatIntProjective

section IntStrictSeparation

open scoped ModuleCatIntProjective

/-- The symmetric sequence in `ModuleCat.{0} ℤ` concentrated in arity `FiniteBijection.mk 2` with
value `ModuleCat.of ℤ ℤ` carrying the trivial `FiniteBijection` action, and `ModuleCat.of ℤ PUnit`
in all other arities. -/
@[expose]
def trivialArityTwoInt : FiniteBijection ⥤ ModuleCat.{0} ℤ where
  obj n := match n.len with | 2 => ModuleCat.of ℤ ℤ | _ => ModuleCat.of ℤ PUnit
  map σ := eqToHom (congrArg
    (fun n : FiniteBijection ↦ match n.len with | 2 => ModuleCat.of ℤ ℤ | _ => ModuleCat.of ℤ PUnit)
    (FiniteBijection.eq_of_hom σ))
  map_id _ := eqToHom_refl _ _
  map_comp _ _ := (eqToHom_trans _ _).symm

/-- Definitional object formula for `trivialArityTwoInt` at arity `n : FiniteBijection`. -/
lemma trivialArityTwoInt_obj_def (n : FiniteBijection) :
    trivialArityTwoInt.obj n =
      match n.len with | 2 => ModuleCat.of ℤ ℤ | _ => ModuleCat.of ℤ PUnit := rfl

/-- At arity `2`, `trivialArityTwoInt` evaluates to `ModuleCat.of ℤ ℤ`. -/
@[simp, grind =]
lemma trivialArityTwoInt_obj_mk_two :
    trivialArityTwoInt.obj (FiniteBijection.mk 2) = ModuleCat.of ℤ ℤ := rfl

/-- Outside arity `2`, `trivialArityTwoInt` evaluates to the zero module `ModuleCat.of ℤ PUnit`. -/
lemma trivialArityTwoInt_obj_of_ne {n : FiniteBijection} (hn : n ≠ FiniteBijection.mk 2) :
    trivialArityTwoInt.obj n = ModuleCat.of ℤ PUnit := by
  cases n with
  | mk len => match len with | 0 => rfl | 1 => rfl | 2 => exact (hn rfl).elim | _ + 3 => rfl

/-- Every endomorphism `σ : n ⟶ n` acts as the identity on `trivialArityTwoInt`. -/
lemma trivialArityTwoInt_map_eq_id {n : FiniteBijection} (σ : n ⟶ n) :
    trivialArityTwoInt.map σ = 𝟙 (trivialArityTwoInt.obj n) := by simp [trivialArityTwoInt]

/-- The arity-`2` component of `trivialArityTwoInt` is nontrivial (`ℤ`). -/
theorem nontrivial_trivialArityTwoInt_obj_mk_two :
    Nontrivial (trivialArityTwoInt.obj (FiniteBijection.mk 2)) := inferInstanceAs (Nontrivial ℤ)

/-- `trivialArityTwoInt` is levelwise cofibrant in `ModuleCat.{0} ℤ`: at arity `2` its value `ℤ` is
free of rank `1` hence projective, and at all other arities `PUnit` is zero hence projective. -/
theorem isLevelwiseCofibrant_trivialArityTwoInt : IsLevelwiseCofibrant trivialArityTwoInt := by
  rw [isLevelwiseCofibrant_iff]; intro n
  rw [isCofibrant_iff, cofibration_iff, ModuleCatIntProjective.cofibrations_moduleCatInt_eq,
    llp_epimorphisms_initial_to_iff_projective]
  by_cases hn : n = FiniteBijection.mk 2
  · subst hn; exact inferInstanceAs (Projective (ModuleCat.of ℤ ℤ))
  · rw [trivialArityTwoInt_obj_of_ne hn]
    exact (show IsZero (ModuleCat.of ℤ PUnit) by rw [IsZero.iff_id_eq_zero]; ext).projective

private lemma eq_id_or_swap_of_hom_mk_two (ρ : FiniteBijection.mk 2 ⟶ FiniteBijection.mk 2) :
    ρ = 𝟙 (FiniteBijection.mk 2) ∨
      ρ = (⟨Equiv.swap (0 : Fin 2) 1⟩ : FiniteBijection.mk 2 ⟶ FiniteBijection.mk 2) := by
  let e : Fin 2 ≃ Fin 2 := ρ.toEquiv
  have hne01 : (e 0).val ≠ (e 1).val := fun h ↦ absurd (e.injective (Fin.ext h)) (by decide)
  have h0lt : (e 0).val < 2 := (e 0).isLt
  have h1lt : (e 1).val < 2 := (e 1).isLt
  have hcases : (e 0).val = 0 ∧ (e 1).val = 1 ∨ (e 0).val = 1 ∧ (e 1).val = 0 := by omega
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl <| FiniteBijection.hom_ext fun i ↦ Fin.ext <| by
      have := i.isLt; match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
  · exact Or.inr <| FiniteBijection.hom_ext fun i ↦ Fin.ext <| by
      have := i.isLt; match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb

/-- Strict separation witness: `trivialArityTwoInt` is NOT projectively cofibrant. Lifting against
the levelwise surjective counit `ε : (freeSymmetricSeq (mk 2)).obj ℤ ⟶ trivialArityTwoInt` would
yield a `Σ₂`-equivariant section whose arity-`2` coordinates on `1 : ℤ` are equal (`a = b`) yet sum
to `1` (`a + a = 1` in `ℤ`), which is impossible. -/
theorem not_isProjectivelyCofibrant_trivialArityTwoInt :
    ¬ IsProjectivelyCofibrant trivialArityTwoInt := by
  intro hProj
  let two : FiniteBijection := FiniteBijection.mk 2
  let Z : ModuleCat.{0} ℤ := trivialArityTwoInt.obj two
  let ε : (freeSymmetricSeq two).obj Z ⟶ trivialArityTwoInt :=
    (freeSymmetricSeqAdj two).counit.app trivialArityTwoInt
  -- Step 1: Verify the counit `ε` is a levelwise trivial fibration (surjective at every arity).
  have hε : symmetricSeqLevelwiseTrivialFibrations (ModuleCat.{0} ℤ) ε := by
    rw [mem_symmetricSeqLevelwiseTrivialFibrations_iff]; intro m; refine ⟨?_, ?_⟩
    · rw [fibration_iff, ModuleCatIntProjective.fibrations_moduleCatInt_eq,
        MorphismProperty.epimorphisms.iff]
      by_cases hm : m = two
      · subst hm
        exact epi_of_epi_fac ((freeSymmetricSeqAdj two).right_triangle_components
          trivialArityTwoInt : (freeSymmetricSeqAdj two).unit.app Z ≫ ε.app two = 𝟙 Z)
      · rw [ModuleCat.epi_iff_surjective]; intro y
        exact ⟨0, @Subsingleton.elim (trivialArityTwoInt.obj m)
          (by rw [trivialArityTwoInt_obj_of_ne hm]; infer_instance) _ _⟩
    · rw [weakEquivalence_iff, ModuleCatIntProjective.weakEquivalences_moduleCatInt_eq]; trivial
  -- Step 2: Lift `initial.to trivialArityTwoInt` against `ε` to obtain a natural section `s`.
  have hLift : HasLiftingProperty (initial.to trivialArityTwoInt) ε := hProj ε hε
  have sq : CommSq (initial.to ((freeSymmetricSeq two).obj Z))
      (initial.to trivialArityTwoInt) ε (𝟙 trivialArityTwoInt) := ⟨initial.hom_ext _ _⟩
  let s : trivialArityTwoInt ⟶ (freeSymmetricSeq two).obj Z := sq.lift
  have hsε : s.app two ≫ ε.app two = 𝟙 Z := congr_app sq.fac_right two
  -- Step 3: Decompose `ε.app two` into coordinate projections and deduce `a + a = 1` in `ℤ`.
  let τ : two ⟶ two := ⟨Equiv.swap (0 : Fin 2) 1⟩
  have hne : (𝟙 two : two ⟶ two) ≠ τ := fun h ↦ by
    have := congrArg (fun f : two ⟶ two ↦ f.toEquiv 0) h; simp [τ] at this
  let Ftwo : ModuleCat.{0} ℤ := ((freeSymmetricSeq two).obj Z).obj two
  let ι' (ρ : two ⟶ two) : Z ⟶ Ftwo := Sigma.ι (fun _ : two ⟶ two ↦ Z) ρ
  have hom_ext_Ftwo {W : ModuleCat.{0} ℤ} {f₁ f₂ : Ftwo ⟶ W}
      (h : ∀ ρ : two ⟶ two, ι' ρ ≫ f₁ = ι' ρ ≫ f₂) : f₁ = f₂ := Sigma.hom_ext _ _ h
  let proj (σ₀ : two ⟶ two) : Ftwo ⟶ Z := Sigma.desc fun ρ ↦ if ρ = σ₀ then 𝟙 Z else 0
  have hι_proj (ρ σ₀ : two ⟶ two) : ι' ρ ≫ proj σ₀ = if ρ = σ₀ then 𝟙 Z else 0 :=
    colimit.ι_desc _ _
  have hsum : proj (𝟙 two) + proj τ = ε.app two := by
    refine hom_ext_Ftwo fun ρ ↦ ?_
    have hε_app : ι' ρ ≫ ε.app two = 𝟙 Z :=
      (ι_freeSymmetricSeqAdj_counit_app_app two trivialArityTwoInt two ρ).trans
        (trivialArityTwoInt_map_eq_id ρ)
    rw [Preadditive.comp_add, hι_proj, hι_proj, hε_app]
    rcases eq_id_or_swap_of_hom_mk_two ρ with hρ | hρ
    · change ρ = 𝟙 two at hρ; subst hρ; simp [hne]
    · change ρ = τ at hρ; subst hρ; simp [hne.symm]
  have hswap : ((freeSymmetricSeq two).obj Z).map τ ≫ proj τ = proj (𝟙 two) := by
    refine hom_ext_Ftwo fun ρ ↦ ?_
    have hiff : ρ ≫ τ = τ ↔ ρ = 𝟙 two :=
      ⟨fun h ↦ by simpa using h =≫ inv τ, fun h ↦ by simp [h]⟩
    have hmap : ι' ρ ≫ ((freeSymmetricSeq two).obj Z).map τ = ι' (ρ ≫ τ) :=
      ι_freeSymmetricSeq_obj_map two Z τ ρ
    rw [← Category.assoc, hmap, hι_proj, hι_proj]; simp [hiff]
  have hequiv : s.app two ≫ ((freeSymmetricSeq two).obj Z).map τ = s.app two := by
    have hnat := (s.naturality τ).symm
    rwa [trivialArityTwoInt_map_eq_id, Category.id_comp] at hnat
  have hcoord : s.app two ≫ proj τ = s.app two ≫ proj (𝟙 two) := by
    rw [← hswap, ← Category.assoc, hequiv]
  have htwo : s.app two ≫ proj (𝟙 two) + s.app two ≫ proj (𝟙 two) = 𝟙 Z := by
    rw [← hsε, ← hsum, Preadditive.comp_add, hcoord]
  let fEnd : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := s.app two ≫ proj (𝟙 two)
  have htwo' : fEnd + fEnd = 𝟙 (ModuleCat.of ℤ ℤ) := htwo
  let a : ℤ := fEnd.hom (1 : ℤ)
  have eval1 : a + a = 1 :=
    congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ (f.hom (1 : ℤ) : ℤ)) htwo'
  omega

/-- Positive witness on `ModuleCat.{0} ℤ`: the free symmetric sequence at arity `2` generated by
`ModuleCat.of ℤ ℤ` is projectively cofibrant (and nontrivial at arity `2`). -/
theorem isProjectivelyCofibrant_freeSymmetricSeq_int_arityTwo :
    IsProjectivelyCofibrant
      ((freeSymmetricSeq (FiniteBijection.mk 2)).obj (ModuleCat.of ℤ ℤ)) := by
  apply isProjectivelyCofibrant_freeSymmetricSeq_obj
  rw [isCofibrant_iff, cofibration_iff, ModuleCatIntProjective.cofibrations_moduleCatInt_eq,
    llp_epimorphisms_initial_to_iff_projective]
  exact inferInstanceAs (Projective (ModuleCat.of ℤ ℤ))

/-- Nontriviality of the positive projective-cofibrancy witness at arity `2`. -/
theorem nontrivial_freeSymmetricSeq_int_arityTwo_obj :
    Nontrivial (((freeSymmetricSeq (FiniteBijection.mk 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (FiniteBijection.mk 2)) := by
  let two := FiniteBijection.mk 2
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let η : Z ⟶ ((freeSymmetricSeq two).obj Z).obj two :=
    (freeSymmetricSeqAdj (C := ModuleCat.{0} ℤ) two).unit.app Z
  let εtwo : ((freeSymmetricSeq two).obj Z).obj two ⟶ Z :=
    ((freeSymmetricSeqAdj (C := ModuleCat.{0} ℤ) two).counit.app trivialArityTwoInt).app two
  refine ⟨⟨η.hom (0 : ℤ), η.hom (1 : ℤ), fun h ↦ ?_⟩⟩
  have hret : η ≫ εtwo = 𝟙 Z :=
    (freeSymmetricSeqAdj (C := ModuleCat.{0} ℤ) two).right_triangle_components trivialArityTwoInt
  have h01 : (show ℤ from εtwo.hom (η.hom (0 : ℤ))) = (show ℤ from εtwo.hom (η.hom (1 : ℤ))) :=
    congrArg (fun x ↦ (show ℤ from εtwo.hom x)) h
  have hcomp0 : (show ℤ from εtwo.hom (η.hom (0 : ℤ))) = 0 :=
    congrArg (fun f : Z ⟶ Z ↦ (show ℤ from f.hom (0 : ℤ))) hret
  have hcomp1 : (show ℤ from εtwo.hom (η.hom (1 : ℤ))) = 1 :=
    congrArg (fun f : Z ⟶ Z ↦ (show ℤ from f.hom (1 : ℤ))) hret
  exact zero_ne_one (hcomp0.symm.trans (h01.trans hcomp1))

/-- Negative witness for `IsLevelwiseCofibrant` on `ModuleCat.{0} ℤ`: the constant symmetric
sequence at `ℤ/2ℤ` has nontrivial components yet fails to be levelwise cofibrant because `ℤ/2ℤ` is
not projective over `ℤ`. -/
theorem not_isLevelwiseCofibrant_const_zmodTwo :
    ¬ IsLevelwiseCofibrant
      ((Functor.const FiniteBijection).obj (ModuleCat.of ℤ (ZMod 2))) := by
  rw [isLevelwiseCofibrant_iff]; intro h
  have hProj : Projective (ModuleCat.of ℤ (ZMod 2)) := by
    have h0 := h (FiniteBijection.mk 0)
    rwa [Functor.const_obj_obj, isCofibrant_iff, cofibration_iff,
      ModuleCatIntProjective.cofibrations_moduleCatInt_eq,
      llp_epimorphisms_initial_to_iff_projective] at h0
  let q : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hq : Epi q := by
    rw [ModuleCat.epi_iff_surjective]; intro y
    let y' : ZMod 2 := y
    exact ⟨(y'.val : ℤ), by change ((y'.val : ℤ) : ZMod 2) = y'; simp⟩
  obtain ⟨s, hs⟩ := hProj.factors (𝟙 (ModuleCat.of ℤ (ZMod 2))) q
  let b : ℤ := s.hom (1 : ZMod 2)
  have htwo : b + b = 0 := by
    change s.hom (1 : ZMod 2) + s.hom (1 : ZMod 2) = (0 : ℤ)
    rw [← map_add, (by decide : (1 : ZMod 2) + 1 = 0), map_zero]
  have hs0 : s.hom (1 : ZMod 2) = (0 : ℤ) := by change b = 0; omega
  have hsq : q.hom (s.hom (1 : ZMod 2)) = (1 : ZMod 2) :=
    congrArg (fun f : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) ↦ f.hom (1 : ZMod 2)) hs
  rw [hs0, map_zero] at hsq
  exact zero_ne_one hsq

/-- Existential strict separation of levelwise cofibrancy from projective cofibrancy on nontrivial
symmetric sequences in `ModuleCat.{0} ℤ`. -/
theorem exists_nontrivial_isLevelwiseCofibrant_and_not_isProjectivelyCofibrant :
    ∃ M : FiniteBijection ⥤ ModuleCat.{0} ℤ,
      Nontrivial (M.obj (FiniteBijection.mk 2)) ∧
        IsLevelwiseCofibrant M ∧ ¬ IsProjectivelyCofibrant M :=
  ⟨trivialArityTwoInt, nontrivial_trivialArityTwoInt_obj_mk_two,
    isLevelwiseCofibrant_trivialArityTwoInt, not_isProjectivelyCofibrant_trivialArityTwoInt⟩

end IntStrictSeparation
end PaperLib.AlgebraicTopology.ModelCategory
