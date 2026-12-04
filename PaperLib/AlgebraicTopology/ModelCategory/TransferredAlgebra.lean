/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Transferred Homotopical Structures and Forgetful Cellular Cofibrancy

Given a functor `U : D ⥤ C` into a category `C` equipped with classes of fibrations and weak
equivalences, right transfer creates fibrations
(`PaperLib.HomotopicalAlgebra.transferredFibrations U`), weak equivalences
(`PaperLib.HomotopicalAlgebra.transferredWeakEquivalences U`), and trivial fibrations
(`PaperLib.HomotopicalAlgebra.transferredTrivialFibrations U`) as inverse images along `U`, and
defines `PaperLib.HomotopicalAlgebra.transferredCofibrations U` as the left lifting class
`(transferredTrivialFibrations U).llp`, with cofibrant objects
`PaperLib.HomotopicalAlgebra.IsTransferredCofibrant U A` characterized by membership of
`initial.to A` in `transferredCofibrations U`.

We establish the full left-saturation calculus of `transferredCofibrations U`, adjunction transfer
along any left adjoint `F ⊣ U` (including generating-cofibration identities, free objects,
Eilenberg–Moore monad algebras `Monad.Algebra T`, and retracts of `RelativeCellComplex`es built
from free images of base left-lifting maps), and the Spitzweck–Berger–Moerdijk forgetful cellular
cofibrancy criterion together with its unconditional initial-object sharpness converse and
concrete nontrivial positive and negative witnesses on involution-monad algebras over `Bool`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.HomotopicalAlgebra.transferredFibrations`,
  `PaperLib.HomotopicalAlgebra.transferredWeakEquivalences`,
  `PaperLib.HomotopicalAlgebra.transferredTrivialFibrations`,
  `PaperLib.HomotopicalAlgebra.transferredCofibrations`: right-transferred homotopical morphism
  classes along `U : D ⥤ C`.
- `PaperLib.HomotopicalAlgebra.IsTransferredCofibrant`: right-transferred cofibrancy of objects
  in `D`.
- `PaperLib.HomotopicalAlgebra.instHasInitialMonadAlgebra`: scoped `HasInitial (Monad.Algebra T)`
  instance inherited from `HasInitial C` via `Monad.free T`.

## Main results

- `PaperLib.HomotopicalAlgebra.transferredCofibrations_of_isIso` and closure instances
  (`instIsMultiplicativeTransferredCofibrations`,
  `instIsStableUnderRetractsTransferredCofibrations`,
  `instIsStableUnderCobaseChangeTransferredCofibrations`,
  `instIsStableUnderCoproductsTransferredCofibrations`,
  `instIsStableUnderTransfiniteCompositionTransferredCofibrations`): left-saturation calculus of
  transferred cofibrations.
- `PaperLib.HomotopicalAlgebra.map_mem_transferredCofibrations`,
  `PaperLib.HomotopicalAlgebra.transferredCofibrations_eq_llp_rlp_strictMap`,
  `PaperLib.HomotopicalAlgebra.isTransferredCofibrant_freeObj`,
  `PaperLib.HomotopicalAlgebra.isTransferredCofibrant_monadFreeObj`,
  `PaperLib.HomotopicalAlgebra.retract_mem_transferredCofibrations_of_relativeCellComplex`:
  adjunction, Eilenberg–Moore monad algebra, and relative cell complex transfer theorems.
- `PaperLib.HomotopicalAlgebra.cofibration_map_of_retract_transfiniteComposition`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_obj_of_cellular_retract`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_map_initial_of_forall_isTransferredCofibrant`:
  forgetful cofibrancy of cellular retracts and sharpness at the initial object.
- `PaperLib.HomotopicalAlgebra.exists_nontrivial_isTransferredCofibrant`,
  `PaperLib.HomotopicalAlgebra.exists_nontrivial_not_isTransferredCofibrant`,
  `PaperLib.HomotopicalAlgebra.exists_nontrivial_transferredCofibrations`,
  `PaperLib.HomotopicalAlgebra.exists_nontrivial_not_transferredCofibrations`: nontrivial positive
  and negative witnesses on involution-monad algebras over `Bool`.

## References

* C. Berger and I. Moerdijk, *Axiomatic homotopy theory for operads*, Comment. Math. Helv. **78**
  (2003), 805–831, doi:10.1007/s00014-003-0772-y.
* C. Berger and I. Moerdijk, *Resolution of coloured operads and rectification of homotopy
  algebras*, Contemporary Mathematics **431**, Amer. Math. Soc., Providence, RI (2007), 31–58,
  doi:10.1090/conm/431/08265.
* S. Schwede and B. E. Shipley, *Algebras and modules in monoidal model categories*, Proc. London
  Math. Soc. (3) **80** (2000), 491–511, doi:10.1112/s002461150001220x.
* P. S. Hirschhorn, *Model Categories and Their Localizations*, Mathematical Surveys and
  Monographs **99**, Amer. Math. Soc., Providence, RI (2009), doi:10.1090/surv/099.
* F. Muro, *Homotopy theory of nonsymmetric operads*, Algebr. Geom. Topol. **11** (2011),
  1541–1599, doi:10.2140/agt.2011.11.1541.
* [D. G. Quillen, *Homotopical algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43,
  Springer, doi:10.1007/bfb0097438.
* B. Fresse, *Modules over Operads and Functors*, Lecture Notes in Mathematics **1967**, Springer,
  Berlin (2009), doi:10.1007/978-3-540-89056-0.

## Tags

model category, transferred model structure, right transfer, monad algebra,
Eilenberg–Moore category, relative cell complex, cofibrant object
-/

public section

universe w w' t v₁ v₂ u₁ u₂

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace PaperLib.HomotopicalAlgebra

section MonadAlgebraInitial

variable {C : Type u₁} [Category.{v₁} C]

/-- When the base category `C` has an initial object, the Eilenberg–Moore category
`Monad.Algebra T` inherits an initial object preserved from `⊥_ C` by the left adjoint
`Monad.free T`. -/
scoped instance instHasInitialMonadAlgebra (T : Monad C) [HasInitial C] :
    HasInitial (Monad.Algebra T) := by
  have : PreservesColimitsOfSize (Monad.free T) := (Monad.adj T).leftAdjoint_preservesColimits
  exact hasInitial_of_hasInitial_of_preservesColimit (Monad.free T)

end MonadAlgebraInitial

section Definitions

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (U : D ⥤ C)

section Fibrations

variable [CategoryWithFibrations C]

/-- The class of right-transferred fibrations in `D` along `U : D ⥤ C`, consisting of morphisms
whose image under `U` is a fibration in `C`. -/
@[expose] def transferredFibrations : MorphismProperty D :=
  (fibrations C).inverseImage U

/-- Definitional equality for `transferredFibrations`. -/
lemma transferredFibrations_def :
    transferredFibrations U = (fibrations C).inverseImage U := rfl

/-- A morphism `f` belongs to `transferredFibrations U` iff `U.map f` is a fibration in `C`. -/
@[simp, grind =]
lemma mem_transferredFibrations_iff {X Y : D} (f : X ⟶ Y) :
    transferredFibrations U f ↔ Fibration (U.map f) := by
  rw [transferredFibrations_def, inverseImage_iff, fibration_iff]

end Fibrations

section WeakEquivalences

variable [CategoryWithWeakEquivalences C]

/-- The class of right-transferred weak equivalences in `D` along `U : D ⥤ C`, consisting of
morphisms whose image under `U` is a weak equivalence in `C`. -/
@[expose] def transferredWeakEquivalences : MorphismProperty D :=
  (weakEquivalences C).inverseImage U

/-- Definitional equality for `transferredWeakEquivalences`. -/
lemma transferredWeakEquivalences_def :
    transferredWeakEquivalences U = (weakEquivalences C).inverseImage U := rfl

/-- A morphism `f` in `D` belongs to `transferredWeakEquivalences U` iff `U.map f` is a weak
equivalence in `C`. -/
@[simp, grind =]
lemma mem_transferredWeakEquivalences_iff {X Y : D} (f : X ⟶ Y) :
    transferredWeakEquivalences U f ↔ WeakEquivalence (U.map f) := by
  rw [transferredWeakEquivalences_def, inverseImage_iff, weakEquivalence_iff]

end WeakEquivalences

section TrivialFibrationsAndCofibrations

variable [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]

/-- The class of right-transferred trivial fibrations in `D` along `U : D ⥤ C`, consisting of
morphisms whose image under `U` is a trivial fibration in `C`. -/
@[expose] def transferredTrivialFibrations : MorphismProperty D :=
  (trivialFibrations C).inverseImage U

/-- Definitional equality for `transferredTrivialFibrations`. -/
lemma transferredTrivialFibrations_def :
    transferredTrivialFibrations U = (trivialFibrations C).inverseImage U := rfl

/-- Right-transferred trivial fibrations coincide with the intersection of right-transferred
fibrations and right-transferred weak equivalences. -/
theorem transferredTrivialFibrations_eq_inf :
    transferredTrivialFibrations U = transferredFibrations U ⊓ transferredWeakEquivalences U :=
  inverseImage_inf U (fibrations C) (weakEquivalences C)

/-- A morphism `f` in `D` belongs to `transferredTrivialFibrations U` iff `U.map f` is both a
fibration and a weak equivalence in `C`. -/
@[simp, grind =]
lemma mem_transferredTrivialFibrations_iff {X Y : D} (f : X ⟶ Y) :
    transferredTrivialFibrations U f ↔ Fibration (U.map f) ∧ WeakEquivalence (U.map f) := by
  rw [transferredTrivialFibrations_eq_inf]
  exact ⟨fun h ↦ ⟨(mem_transferredFibrations_iff U f).mp h.1,
      (mem_transferredWeakEquivalences_iff U f).mp h.2⟩,
    fun h ↦ ⟨(mem_transferredFibrations_iff U f).mpr h.1,
      (mem_transferredWeakEquivalences_iff U f).mpr h.2⟩⟩

/-- The class of right-transferred cofibrations in `D` along `U : D ⥤ C`, defined by the left
lifting property against `transferredTrivialFibrations U`. -/
@[expose] def transferredCofibrations : MorphismProperty D :=
  (transferredTrivialFibrations U).llp

/-- Definitional equality for `transferredCofibrations`. -/
lemma transferredCofibrations_def :
    transferredCofibrations U = (transferredTrivialFibrations U).llp := rfl

/-- A morphism in `D` is a right-transferred cofibration along `U` if and only if it has the left
lifting property against every morphism in `D` mapped by `U` to a fibration and weak equivalence
in `C`. -/
theorem mem_transferredCofibrations_iff {A B : D} (i : A ⟶ B) :
    transferredCofibrations U i ↔
      ∀ ⦃X Y : D⦄ (p : X ⟶ Y), Fibration (U.map p) → WeakEquivalence (U.map p) →
        HasLiftingProperty i p := by
  rw [transferredCofibrations_def]
  refine ⟨fun hi X Y p hp hw ↦ hi p ((mem_transferredTrivialFibrations_iff U p).mpr ⟨hp, hw⟩),
    fun hi X Y p hp ↦ ?_⟩
  obtain ⟨hfib, hweq⟩ := (mem_transferredTrivialFibrations_iff U p).mp hp
  exact hi p hfib hweq

/-- An object `A : D` is transferred-cofibrant along `U : D ⥤ C` if the unique morphism
`initial.to A : ⊥_ D ⟶ A` belongs to `transferredCofibrations U`. -/
@[expose] def IsTransferredCofibrant [HasInitial D] (A : D) : Prop :=
  transferredCofibrations U (initial.to A)

/-- Definitional equality for `IsTransferredCofibrant`. -/
lemma isTransferredCofibrant_def [HasInitial D] (A : D) :
    IsTransferredCofibrant U A = transferredCofibrations U (initial.to A) := rfl

/-- Unfolding equivalence for `IsTransferredCofibrant U A` via `initial.to A`. -/
@[simp, grind =]
lemma isTransferredCofibrant_iff [HasInitial D] (A : D) :
    IsTransferredCofibrant U A ↔ transferredCofibrations U (initial.to A) :=
  Iff.rfl

end TrivialFibrationsAndCofibrations

end Definitions

section ClosureAndAdjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]

section Closure

variable (U : D ⥤ C)

/-- Every isomorphism in `D` is a right-transferred cofibration along `U`. -/
theorem transferredCofibrations_of_isIso {A B : D} (i : A ⟶ B) [IsIso i] :
    transferredCofibrations U i :=
  (transferredTrivialFibrations U).llp_of_isIso i

/-- Right-transferred cofibrations contain identities and are closed under composition. -/
instance instIsMultiplicativeTransferredCofibrations :
    (transferredCofibrations U).IsMultiplicative := by
  rw [transferredCofibrations_def]
  infer_instance

/-- Right-transferred cofibrations are closed under retracts in the arrow category of `D`. -/
instance instIsStableUnderRetractsTransferredCofibrations :
    (transferredCofibrations U).IsStableUnderRetracts := by
  rw [transferredCofibrations_def]
  infer_instance

/-- Right-transferred cofibrations are closed under cobase change along pushouts in `D`. -/
instance instIsStableUnderCobaseChangeTransferredCofibrations :
    (transferredCofibrations U).IsStableUnderCobaseChange := by
  rw [transferredCofibrations_def]
  infer_instance

/-- Right-transferred cofibrations are closed under coproducts of shape `J`. -/
instance instIsStableUnderCoproductsOfShapeTransferredCofibrations (J : Type w) :
    (transferredCofibrations U).IsStableUnderCoproductsOfShape J := by
  rw [transferredCofibrations_def]
  infer_instance

/-- Right-transferred cofibrations are closed under small coproducts in universe `w`. -/
instance instIsStableUnderCoproductsTransferredCofibrations :
    IsStableUnderCoproducts.{w} (transferredCofibrations U) := by
  rw [transferredCofibrations_def]
  infer_instance

/-- Right-transferred cofibrations are closed under transfinite compositions of any well-ordered
shape `J`. -/
instance instIsStableUnderTransfiniteCompositionOfShapeTransferredCofibrations
    (J : Type w) [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] :
    (transferredCofibrations U).IsStableUnderTransfiniteCompositionOfShape J := by
  rw [transferredCofibrations_def]
  infer_instance

/-- Right-transferred cofibrations are closed under transfinite compositions in universe `w`. -/
instance instIsStableUnderTransfiniteCompositionTransferredCofibrations :
    IsStableUnderTransfiniteComposition.{w} (transferredCofibrations U) := by
  rw [transferredCofibrations_def]
  infer_instance

/-- The initial object `⊥_ D` is unconditionally transferred-cofibrant along any functor
`U : D ⥤ C`. -/
theorem isTransferredCofibrant_initial [HasInitial D] :
    IsTransferredCofibrant U (⊥_ D) := by
  rw [isTransferredCofibrant_iff, Subsingleton.elim (initial.to (⊥_ D)) (𝟙 (⊥_ D))]
  exact transferredCofibrations_of_isIso U (𝟙 (⊥_ D))

end Closure

section AdjunctionTransfer

variable {F : C ⥤ D} {U : D ⥤ C}

/-- Along an adjunction `F ⊣ U`, the left adjoint `F` maps every morphism in
`(trivialFibrations C).llp` to a right-transferred cofibration in `D`. -/
theorem map_mem_transferredCofibrations (adj : F ⊣ U) {X Y : C} {i : X ⟶ Y}
    (hi : (trivialFibrations C).llp i) :
    transferredCofibrations U (F.map i) := by
  rw [transferredCofibrations_def]
  exact adj.strictMap_llp_le_llp le_rfl (F.map i) (map_mem_strictMap _ F i hi)

/-- Along an adjunction `F ⊣ U`, if `(cofibrations C, trivialFibrations C)` is a weak
factorization system on `C`, then `F` maps every cofibration in `C` to a right-transferred
cofibration in `D`. -/
theorem map_mem_transferredCofibrations_of_cofibration [CategoryWithCofibrations C]
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    (adj : F ⊣ U) {X Y : C} (i : X ⟶ Y) [Cofibration i] :
    transferredCofibrations U (F.map i) := by
  apply map_mem_transferredCofibrations adj
  rw [trivialFibrations_llp]
  exact mem_cofibrations i

/-- When `trivialFibrations C = I.rlp` for a generating class `I : MorphismProperty C` and
`F ⊣ U`, the transferred trivial fibrations coincide with `(I.strictMap F).rlp`. -/
theorem transferredTrivialFibrations_eq_rlp_strictMap (adj : F ⊣ U) {I : MorphismProperty C}
    (hI : trivialFibrations C = I.rlp) :
    transferredTrivialFibrations U = (I.strictMap F).rlp := by
  rw [transferredTrivialFibrations_def, hI, adj.rlp_strictMap]

/-- When `trivialFibrations C = I.rlp` for a generating class `I : MorphismProperty C` and
`F ⊣ U`, the transferred cofibrations are generated by `I.strictMap F` via
`transferredCofibrations U = (I.strictMap F).rlp.llp`. -/
theorem transferredCofibrations_eq_llp_rlp_strictMap (adj : F ⊣ U) {I : MorphismProperty C}
    (hI : trivialFibrations C = I.rlp) :
    transferredCofibrations U = (I.strictMap F).rlp.llp := by
  rw [transferredCofibrations_def, transferredTrivialFibrations_eq_rlp_strictMap adj hI]

/-- Along an adjunction `F ⊣ U` between categories with initial objects, if `initial.to X` has the
left lifting property against `trivialFibrations C`, then `F.obj X` is transferred-cofibrant
along `U`. -/
theorem isTransferredCofibrant_freeObj [HasInitial C] [HasInitial D] (adj : F ⊣ U) {X : C}
    (hX : (trivialFibrations C).llp (initial.to X)) :
    IsTransferredCofibrant U (F.obj X) := by
  have : PreservesColimitsOfSize F := adj.leftAdjoint_preservesColimits
  let e : ⊥_ D ≅ F.obj (⊥_ C) := (PreservesInitial.iso F).symm
  rw [isTransferredCofibrant_iff, Subsingleton.elim (initial.to (F.obj X))
    (e.hom ≫ F.map (initial.to X))]
  exact (transferredCofibrations U).comp_mem _ _
    (transferredCofibrations_of_isIso U e.hom) (map_mem_transferredCofibrations adj hX)

/-- Along an adjunction `F ⊣ U` between categories with initial objects, if
`(cofibrations C, trivialFibrations C)` is a weak factorization system on `C`, then `F` sends
every cofibrant object of `C` to a transferred-cofibrant object of `D`. -/
theorem isTransferredCofibrant_freeObj_of_isCofibrant [CategoryWithCofibrations C]
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    [HasInitial C] [HasInitial D] (adj : F ⊣ U) (X : C) [IsCofibrant X] :
    IsTransferredCofibrant U (F.obj X) :=
  isTransferredCofibrant_freeObj adj (by
    rw [trivialFibrations_llp]
    exact mem_cofibrations (initial.to X))

/-- For a monad `T` on a category `C` with an initial object, the free Eilenberg–Moore `T`-algebra
`(Monad.free T).obj X` is transferred-cofibrant along `Monad.forget T` whenever `initial.to X`
lies in `(trivialFibrations C).llp`. -/
theorem isTransferredCofibrant_monadFreeObj [HasInitial C] (T : Monad C) {X : C}
    (hX : (trivialFibrations C).llp (initial.to X)) :
    IsTransferredCofibrant (Monad.forget T) ((Monad.free T).obj X) :=
  isTransferredCofibrant_freeObj (Monad.adj T) hX

/-- For a monad `T` on a category `C` with an initial object and a weak factorization system
`(cofibrations C, trivialFibrations C)`, the free Eilenberg–Moore `T`-algebra on any cofibrant
object `X : C` is transferred-cofibrant along `Monad.forget T`. -/
theorem isTransferredCofibrant_monadFreeObj_of_isCofibrant [CategoryWithCofibrations C]
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    [HasInitial C] (T : Monad C) (X : C) [IsCofibrant X] :
    IsTransferredCofibrant (Monad.forget T) ((Monad.free T).obj X) :=
  isTransferredCofibrant_freeObj_of_isCofibrant (Monad.adj T) X

/-- Every relative cell complex in `D` whose basic cells are images under `F` (`F ⊣ U`) of
morphisms in `(trivialFibrations C).llp` belongs to `transferredCofibrations U`. -/
theorem mem_transferredCofibrations_of_relativeCellComplex
    {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {α : J → Type t} {A B : (j : J) → α j → C}
    (adj : F ⊣ U) (g : (j : J) → (k : α j) → A j k ⟶ B j k)
    (hg : ∀ j k, (trivialFibrations C).llp (g j k))
    {X Y : D} {f : X ⟶ Y}
    (c : RelativeCellComplex.{w} (fun j k ↦ F.map (g j k)) f) :
    transferredCofibrations U f := by
  have hmem :
      ((coproducts.{w} (transferredCofibrations U)).pushouts.transfiniteCompositionsOfShape J) f :=
    (c.transfiniteCompositionOfShape'
      (fun s ↦ map_mem_transferredCofibrations adj (hg s.j s.i))).mem
  have hle :
      (coproducts.{w} (transferredCofibrations U)).pushouts.transfiniteCompositionsOfShape J ≤
        (transferredTrivialFibrations U).llp.rlp.llp := by
    rw [transferredCofibrations_def]
    exact transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{w}
      (transferredTrivialFibrations U).llp J
  have hllp := hle f hmem
  rwa [llp_rlp_llp, ← transferredCofibrations_def] at hllp

/-- Any retract in the arrow category of `D` of a relative cell complex built from free images
`F.map (g j k)` (`F ⊣ U`) of morphisms in `(trivialFibrations C).llp` belongs to
`transferredCofibrations U`. -/
theorem retract_mem_transferredCofibrations_of_relativeCellComplex
    {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {α : J → Type t} {A B : (j : J) → α j → C}
    (adj : F ⊣ U) (g : (j : J) → (k : α j) → A j k ⟶ B j k)
    (hg : ∀ j k, (trivialFibrations C).llp (g j k))
    {X' Y' X Y : D} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    (hr : RetractArrow f' f)
    (c : RelativeCellComplex.{w} (fun j k ↦ F.map (g j k)) f) :
    transferredCofibrations U f' :=
  of_retract hr (mem_transferredCofibrations_of_relativeCellComplex adj g hg c)

end AdjunctionTransfer

end ClosureAndAdjunction

section ForgetfulCofibrancy

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- **Spitzweck–Berger–Moerdijk Forgetful Cellularity (Transfinite Step)**: if `U : D ⥤ C`
preserves colimits and well-order-continuous diagrams of shape `J`, and `f : X ⟶ Y` is a
transfinite composition of shape `J` in `D` whose successor steps map under `U` to cofibrations
in `C`, then `Cofibration (U.map f)`. -/
theorem cofibration_map_of_transfiniteComposition
    [CategoryWithCofibrations C]
    {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    [(cofibrations C).IsStableUnderTransfiniteCompositionOfShape J]
    (U : D ⥤ C) [PreservesWellOrderContinuousOfShape J U] [PreservesColimitsOfShape J U]
    {X Y : D} {f : X ⟶ Y} (t : CategoryTheory.TransfiniteCompositionOfShape J f)
    (ht : ∀ (j : J), ¬ IsMax j → Cofibration (U.map (t.F.map (homOfLE (Order.le_succ j))))) :
    Cofibration (U.map f) := by
  let tU : ((cofibrations C).inverseImage U).TransfiniteCompositionOfShape J f :=
    { toTransfiniteCompositionOfShape := t
      map_mem := fun j hj ↦ (cofibration_iff _).mp (ht j hj) }
  rw [cofibration_iff]
  exact transfiniteCompositionsOfShape_le (cofibrations C) J (U.map f) tU.map.mem

/-- **Spitzweck–Berger–Moerdijk Forgetful Cofibrancy Criterion (Retracts)**: if `U : D ⥤ C`
preserves colimits and well-order-continuous diagrams of shape `J`, `(cofibrations C)` is closed
under retracts and transfinite compositions of shape `J`, and `f'` is a retract of a transfinite
composition `f` of shape `J` in `D` with `U`-cofibrant successor steps, then
`Cofibration (U.map f')`. -/
theorem cofibration_map_of_retract_transfiniteComposition
    [CategoryWithCofibrations C] [(cofibrations C).IsStableUnderRetracts]
    {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    [(cofibrations C).IsStableUnderTransfiniteCompositionOfShape J]
    (U : D ⥤ C) [PreservesWellOrderContinuousOfShape J U] [PreservesColimitsOfShape J U]
    {X' Y' X Y : D} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    (hr : RetractArrow f' f) (t : CategoryTheory.TransfiniteCompositionOfShape J f)
    (ht : ∀ (j : J), ¬ IsMax j → Cofibration (U.map (t.F.map (homOfLE (Order.le_succ j))))) :
    Cofibration (U.map f') := by
  have hf : cofibrations C (U.map f) :=
    (cofibration_iff _).mp (cofibration_map_of_transfiniteComposition U t ht)
  rw [cofibration_iff]
  exact of_retract (hr.map U) hf

/-- **Underlying Cofibrancy of Cellular Retract Objects**: if `U.obj (⊥_ D)` is cofibrant in `C`,
`(cofibrations C)` is closed under composition, retracts, and transfinite compositions of shape
`J` preserved by `U`, and `initial.to A` is a retract of a `J`-cellular morphism `⊥_ D ⟶ Y`
with `U`-cofibrant steps, then `IsCofibrant (U.obj A)` holds in `C`. -/
theorem isCofibrant_obj_of_cellular_retract
    [CategoryWithCofibrations C] [HasInitial C] [HasInitial D]
    [(cofibrations C).IsStableUnderComposition] [(cofibrations C).IsStableUnderRetracts]
    {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    [(cofibrations C).IsStableUnderTransfiniteCompositionOfShape J]
    (U : D ⥤ C) [PreservesWellOrderContinuousOfShape J U] [PreservesColimitsOfShape J U]
    (hInit : IsCofibrant (U.obj (⊥_ D)))
    {A Y : D} {f : ⊥_ D ⟶ Y}
    (hr : RetractArrow (initial.to A) f)
    (t : CategoryTheory.TransfiniteCompositionOfShape J f)
    (ht : ∀ (j : J), ¬ IsMax j → Cofibration (U.map (t.F.map (homOfLE (Order.le_succ j))))) :
    IsCofibrant (U.obj A) := by
  have hMap : Cofibration (U.map (initial.to A)) :=
    cofibration_map_of_retract_transfiniteComposition U hr t ht
  exact @isCofibrant_of_cofibration C _ _ _ _ (U.obj (⊥_ D)) (U.obj A)
    (U.map (initial.to A)) hMap hInit

/-- **Initial-Object Sharpness Converse**: because `⊥_ D` is always transferred-cofibrant along
`U`, if every transferred-cofibrant object `A : D` forgets to a cofibrant object `U.obj A` in `C`,
then `U.obj (⊥_ D)` must itself be cofibrant in `C`. -/
theorem isCofibrant_map_initial_of_forall_isTransferredCofibrant
    [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [HasInitial C] [HasInitial D] (U : D ⥤ C)
    (h : ∀ A : D, IsTransferredCofibrant U A → IsCofibrant (U.obj A)) :
    IsCofibrant (U.obj (⊥_ D)) :=
  h (⊥_ D) (isTransferredCofibrant_initial U)

end ForgetfulCofibrancy

section NontrivialWitnesses

/-- The group-action monad on `Type 0` induced by the two-element XOR group `(Bool, xor, false)`,
whose Eilenberg–Moore algebras are `ℤ/2ℤ`-sets with involution action. -/
private def boolXorMonad : Monad (Type 0) where
  obj X := Bool × X
  map f := ↾fun p ↦ (p.1, f p.2)
  η := { app X := ↾fun x ↦ (false, x) }
  μ := { app X := ↾fun p ↦ (xor p.1 p.2.1, p.2.2) }
  assoc X := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext ⟨b₁, ⟨b₂, ⟨b₃, x⟩⟩⟩
    cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  left_unit X := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext ⟨b, x⟩
    cases b <;> rfl
  right_unit X := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext ⟨b, x⟩
    cases b <;> rfl

private local instance instCategoryWithFibrationsTypeZero : CategoryWithFibrations (Type 0) where
  fibrations := epimorphisms (Type 0)

private local instance instCategoryWithWeakEquivalencesTypeZero :
    CategoryWithWeakEquivalences (Type 0) where
  weakEquivalences := ⊤

/-- The two-element `boolXorMonad`-algebra on `Bool` equipped with the trivial `ℤ/2ℤ`-action
`(b, x) ↦ x`. -/
private noncomputable def trivialBoolXorAlgebra : Monad.Algebra boolXorMonad where
  A := Bool
  a := ↾fun p ↦ p.2
  unit := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    rfl
  assoc := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext ⟨b₁, ⟨b₂, x⟩⟩
    rfl

private lemma nontrivial_boolXorAlgebra : Nontrivial (Monad.Algebra boolXorMonad) := by
  refine ⟨(Monad.free boolXorMonad).obj PEmpty, trivialBoolXorAlgebra, fun h ↦ ?_⟩
  have hA : (Bool × PEmpty : Type 0) = Bool := congrArg Monad.Algebra.A h
  exact ((Equiv.cast hA.symm) true).2.elim

private lemma initial_boolXorAlgebra_empty :
    IsEmpty (⊥_ Monad.Algebra boolXorMonad).A := by
  have : PreservesColimitsOfSize (Monad.free boolXorMonad) :=
    (Monad.adj boolXorMonad).leftAdjoint_preservesColimits
  let hIso : ⊥_ Monad.Algebra boolXorMonad ≅ (Monad.free boolXorMonad).obj (⊥_ Type 0) :=
    (PreservesInitial.iso (Monad.free boolXorMonad)).symm
  let e : (⊥_ Monad.Algebra boolXorMonad).A ≅ Bool × PEmpty :=
    (Monad.forget boolXorMonad).mapIso hIso ≪≫
      ((Monad.free boolXorMonad ⋙ Monad.forget boolXorMonad).mapIso Types.initialIso)
  exact ⟨fun z ↦ (e.hom z).2.elim⟩

private lemma llp_trivialFibrations_initial_to_bool :
    (trivialFibrations (Type 0)).llp (initial.to Bool) := by
  intro X Y p hp
  have hepi : Epi p := hp.1
  have hsurj : Function.Surjective p := (epi_iff_surjective p).mp hepi
  refine ⟨fun {f g} sq ↦ ⟨⟨{
    l := ↾fun b ↦ Classical.choose (hsurj (g b))
    fac_left := by
      apply TypeCat.Hom.ext
      ext z
      exact (Types.initialIso.hom z).elim
    fac_right := by
      apply TypeCat.Hom.ext
      ext b
      exact Classical.choose_spec (hsurj (g b)) }⟩⟩⟩

private lemma not_isTransferredCofibrant_trivialBoolXorAlgebra :
    ¬ IsTransferredCofibrant (Monad.forget boolXorMonad) trivialBoolXorAlgebra := by
  intro hCof
  rw [isTransferredCofibrant_iff, mem_transferredCofibrations_iff] at hCof
  let p : (Monad.free boolXorMonad).obj Bool ⟶ trivialBoolXorAlgebra :=
    { f := ↾fun q ↦ q.2
      h := by
        apply TypeCat.Hom.ext
        apply TypeCat.Fun.ext
        funext ⟨b₁, ⟨b₂, x⟩⟩
        rfl }
  have hpFib : Fibration ((Monad.forget boolXorMonad).map p) := by
    rw [fibration_iff]
    change Epi (↾fun q : Bool × Bool ↦ q.2)
    rw [epi_iff_surjective]
    exact fun b ↦ ⟨(false, b), rfl⟩
  have hpWeq : WeakEquivalence ((Monad.forget boolXorMonad).map p) := by
    rw [weakEquivalence_iff]
    trivial
  have hLift : HasLiftingProperty (initial.to trivialBoolXorAlgebra) p := hCof p hpFib hpWeq
  have sq : CommSq (initial.to ((Monad.free boolXorMonad).obj Bool))
      (initial.to trivialBoolXorAlgebra) p (𝟙 trivialBoolXorAlgebra) :=
    ⟨Subsingleton.elim _ _⟩
  let l := sq.lift
  have hl : (xor true (l.f true).1, (l.f true).2) = l.f true :=
    congrArg (fun k : (boolXorMonad : Type 0 ⥤ Type 0).obj trivialBoolXorAlgebra.A ⟶
      ((Monad.free boolXorMonad).obj Bool).A ↦ k (true, true)) l.h
  have hl1 : xor true (l.f true).1 = (l.f true).1 := congrArg Prod.fst hl
  cases hval : (l.f true).1 <;> rw [hval] at hl1 <;> cases hl1

/-- Concrete `[Nontrivial]` positive witness for `IsTransferredCofibrant` on Eilenberg–Moore
monad algebras over `Bool`. -/
theorem exists_nontrivial_isTransferredCofibrant :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : CategoryWithFibrations C)
      (_ : CategoryWithWeakEquivalences C) (D : Type 1) (_ : Category.{0} D)
      (_ : HasInitial D) (_ : Nontrivial D) (U : D ⥤ C) (A : D),
      IsTransferredCofibrant U A :=
  ⟨Type 0, inferInstance, inferInstance, inferInstance,
    Monad.Algebra boolXorMonad, inferInstance, inferInstance, nontrivial_boolXorAlgebra,
    Monad.forget boolXorMonad, (Monad.free boolXorMonad).obj Bool,
    isTransferredCofibrant_monadFreeObj boolXorMonad llp_trivialFibrations_initial_to_bool⟩

/-- Concrete `[Nontrivial]` negative witness for `IsTransferredCofibrant` on Eilenberg–Moore
monad algebras over `Bool`: the trivial-action algebra on `Bool` fails to lift against the
surjective free resolution `(Bool × Bool) ⟶ Bool`. -/
theorem exists_nontrivial_not_isTransferredCofibrant :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : CategoryWithFibrations C)
      (_ : CategoryWithWeakEquivalences C) (D : Type 1) (_ : Category.{0} D)
      (_ : HasInitial D) (_ : Nontrivial D) (U : D ⥤ C) (A : D),
      ¬ IsTransferredCofibrant U A :=
  ⟨Type 0, inferInstance, inferInstance, inferInstance,
    Monad.Algebra boolXorMonad, inferInstance, inferInstance, nontrivial_boolXorAlgebra,
    Monad.forget boolXorMonad, trivialBoolXorAlgebra,
    not_isTransferredCofibrant_trivialBoolXorAlgebra⟩

/-- Concrete `[Nontrivial]` positive witness for `transferredCofibrations` between distinct
Eilenberg–Moore monad algebras over `Bool`. -/
theorem exists_nontrivial_transferredCofibrations :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : CategoryWithFibrations C)
      (_ : CategoryWithWeakEquivalences C) (D : Type 1) (_ : Category.{0} D)
      (_ : Nontrivial D) (U : D ⥤ C) (A B : D) (i : A ⟶ B),
      A ≠ B ∧ transferredCofibrations U i := by
  refine ⟨Type 0, inferInstance, inferInstance, inferInstance,
    Monad.Algebra boolXorMonad, inferInstance, nontrivial_boolXorAlgebra,
    Monad.forget boolXorMonad, ⊥_ Monad.Algebra boolXorMonad,
    (Monad.free boolXorMonad).obj Bool, initial.to _, ?_,
    isTransferredCofibrant_monadFreeObj boolXorMonad llp_trivialFibrations_initial_to_bool⟩
  intro hEq
  have hTypeEq : (⊥_ Monad.Algebra boolXorMonad).A = (Bool × Bool) :=
    congrArg Monad.Algebra.A hEq
  exact initial_boolXorAlgebra_empty.false (Equiv.cast hTypeEq.symm (false, false))

/-- Concrete `[Nontrivial]` negative witness for `transferredCofibrations` between distinct
Eilenberg–Moore monad algebras over `Bool`. -/
theorem exists_nontrivial_not_transferredCofibrations :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : CategoryWithFibrations C)
      (_ : CategoryWithWeakEquivalences C) (D : Type 1) (_ : Category.{0} D)
      (_ : Nontrivial D) (U : D ⥤ C) (A B : D) (i : A ⟶ B),
      A ≠ B ∧ ¬ transferredCofibrations U i := by
  refine ⟨Type 0, inferInstance, inferInstance, inferInstance,
    Monad.Algebra boolXorMonad, inferInstance, nontrivial_boolXorAlgebra,
    Monad.forget boolXorMonad, ⊥_ Monad.Algebra boolXorMonad,
    trivialBoolXorAlgebra, initial.to _, ?_,
    not_isTransferredCofibrant_trivialBoolXorAlgebra⟩
  intro hEq
  have hTypeEq : (⊥_ Monad.Algebra boolXorMonad).A = Bool :=
    congrArg Monad.Algebra.A hEq
  exact initial_boolXorAlgebra_empty.false (Equiv.cast hTypeEq.symm true)

end NontrivialWitnesses

end PaperLib.HomotopicalAlgebra
