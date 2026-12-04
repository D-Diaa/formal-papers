/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ModelCategory.PushoutProduct
public import PaperLib.AlgebraicTopology.ModelCategory.TransferredAlgebra

import Mathlib.Basic.Finite.Prod
import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# Planar Operadic Schur Functors and Cofibrancy Preservation

This module defines planar (non-symmetric) operadic Schur endofunctors on monoidal categories and
proves their cofibrancy, trivial-cofibrancy, and free-monad-algebra cofibrancy preservation under
the pushout-product axioms:

- **Planar Schur endofunctors** (`PaperLib.HomotopicalAlgebra.planarSchurObj`,
  `PaperLib.HomotopicalAlgebra.planarSchurMap`, `PaperLib.HomotopicalAlgebra.planarSchurFunctor`,
  `PaperLib.HomotopicalAlgebra.planarSchurNatTrans`): for any index type `ι` with an arity map
  `arity : ι → ℕ` and an `ι`-indexed family `M : ι → C` of objects in a monoidal category `C`
  possessing `ι`-indexed coproducts, sends `X` to
  $\coprod_{i \in \iota} M(i) \otimes X^{\otimes \mathrm{arity}(i)}$ and `f : X ⟶ Y` to
  $\coprod_{i \in \iota} (\mathrm{id}_{M(i)} \otimes f^{\otimes \mathrm{arity}(i)})$, functorially
  in both `X` and the coefficient family `M`, together with subset-graded (`I : Set ℕ`) and full
  `ℕ`-graded specializations (`PaperLib.HomotopicalAlgebra.subsetPlanarSchurFunctor`,
  `PaperLib.HomotopicalAlgebra.gradedPlanarSchurFunctor`).
- **Initial-object evaluation** (`PaperLib.HomotopicalAlgebra.isInitialPlanarSchurObjOfPos`,
  `PaperLib.HomotopicalAlgebra.planarSchurInitialIso`): when `⊗` preserves initial objects in both
  variables, all positive-arity planar Schur functors send `⊥_ C` to an initial object, and the
  full `ℕ`-graded planar Schur functor identifies `planarSchurObj id M (⊥_ C) ≅ M 0`.
- **Cofibrancy preservation** (`PaperLib.HomotopicalAlgebra.cofibration_planarSchurMap`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_planarSchurMap`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_planarSchurObj`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_planarSchurObj_of_pos`,
  `PaperLib.HomotopicalAlgebra.cofibration_subsetPlanarSchurFunctor_map`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_gradedPlanarSchurFunctor_obj`,
  `PaperLib.HomotopicalAlgebra.cofibration_planarSchurNatTrans_app`): planar Schur functors with
  cofibrant coefficients preserve cofibrations and trivial cofibrations with cofibrant domain
  (without requiring a cofibrant monoidal unit) and preserve cofibrant objects (assuming a cofibrant
  unit, or unconditionally when all arities are positive), while cofibrations of coefficients induce
  objectwise cofibrations on cofibrant inputs.
- **Bridge to Eilenberg–Moore monad algebras**
  (`PaperLib.HomotopicalAlgebra.isCofibrant_monadFreeObj_of_planarSchurIso`,
`PaperLib.HomotopicalAlgebra.isCofibrant_and_isTransferredCofibrant_monadFreeObj_of_planarSchurIso`
  ): for any monad `T : Monad C` whose underlying endofunctor is naturally isomorphic to a planar
  Schur functor with cofibrant coefficients, free `T`-algebras on cofibrant generators are both
  underlying-cofibrant in `C` and right-transferred cofibrant along `Monad.forget T`.
- **Concrete nontrivial separation results**: positive cofibrancy and weak-equivalence instances on
  `Bool` in `Type`, together with negative separation theorems when the input morphism fails
  cofibrancy (`boolConstTrueHom`) or when a coefficient object fails cofibrancy under
  cofinite-complement monomorphisms
  (`PaperLib.HomotopicalAlgebra.cofiniteMonoCategoryWithCofibrations`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.HomotopicalAlgebra.planarSchurObj`, `PaperLib.HomotopicalAlgebra.planarSchurMap`,
  `PaperLib.HomotopicalAlgebra.planarSchurFunctor`: general `ι`-indexed planar Schur endofunctor
  `X ↦ ∐ i, M i ⊗ X^{⊗ arity i}`.
- `PaperLib.HomotopicalAlgebra.planarSchurNatTransApp`,
  `PaperLib.HomotopicalAlgebra.planarSchurNatTrans`: natural transformations induced by coefficient
  morphisms `∀ i, M i ⟶ N i`.
- `PaperLib.HomotopicalAlgebra.subsetPlanarSchurFunctor`,
  `PaperLib.HomotopicalAlgebra.gradedPlanarSchurFunctor`: specializations to `I : Set ℕ` and `ℕ`.
- `PaperLib.HomotopicalAlgebra.isInitialTensorPowOfPos`,
  `PaperLib.HomotopicalAlgebra.isInitialPlanarSchurObjOfPos`,
  `PaperLib.HomotopicalAlgebra.planarSchurInitialIso`: initial-object evaluation and nullary
  identification `≅ M 0`.
- `PaperLib.HomotopicalAlgebra.cofiniteMonoCategoryWithCofibrations`: cofinite-complement
  monomorphism cofibration structure on `Type` separating coefficient cofibrancy.

## Main results

- `PaperLib.HomotopicalAlgebra.cofibration_planarSchurMap`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_planarSchurMap`,
  `PaperLib.HomotopicalAlgebra.mem_trivialCofibrations_planarSchurMap`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_planarSchurObj`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_planarSchurObj_of_pos`,
  `PaperLib.HomotopicalAlgebra.cofibration_subsetPlanarSchurFunctor_map`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_gradedPlanarSchurFunctor_obj`,
  `PaperLib.HomotopicalAlgebra.cofibration_planarSchurNatTrans_app`: cofibrancy and
  trivial-cofibrancy preservation theorems.
- `PaperLib.HomotopicalAlgebra.isCofibrant_monadFreeObj_of_planarSchurIso`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_monadFreeObj_of_planarSchurEq`, and
`PaperLib.HomotopicalAlgebra.isCofibrant_and_isTransferredCofibrant_monadFreeObj_of_planarSchurIso`
  give underlying and transferred cofibrancy of free Eilenberg–Moore algebras over planar Schur
  monads.
- `PaperLib.HomotopicalAlgebra.cofibration_planarSchurMap_boolNot`,
  `PaperLib.HomotopicalAlgebra.not_cofibration_planarSchurMap_boolConstTrue`,
  `PaperLib.HomotopicalAlgebra.not_isCofibrant_planarSchurObj_cofiniteMono_nat`: nontrivial positive
  and negative separation results on `Type`.

## References

* [D. G. Quillen, *Homotopical algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43, Ch.
  I–II, MR223432.
* [P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*][goerss-jardine-2009] (2009),
  Birkhäuser Verlag, Basel, Ch. II, doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7,
  MR2840650.
* M. Hovey, *Model Categories*, Mathematical Surveys and Monographs **63**, American Mathematical
  Society, Providence, RI (1999), Chapter 4.
* C. Berger and I. Moerdijk, *Axiomatic homotopy theory for operads*, Comment. Math. Helv. **78**
  (2003), 805–831.

## Tags

planar Schur functor, operad, model category, pushout-product, cofibrancy, Eilenberg–Moore algebra
-/

public section

universe w v u

open CategoryTheory Limits MonoidalCategory TauCeti
open HomotopicalAlgebra

namespace PaperLib.HomotopicalAlgebra

section PlanarSchurFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type w}
  [HasCoproductsOfShape ι C]

/-- Object action $\coprod_{i \in \iota} M(i) \otimes X^{\otimes \mathrm{arity}(i)}$ of the planar
operadic Schur functor associated to an arity function `arity : ι → ℕ` and coefficient family
`M : ι → C`. -/
noncomputable abbrev planarSchurObj (arity : ι → ℕ) (M : ι → C) (X : C) : C :=
  ∐ fun i ↦ M i ⊗ tensorPow X (arity i)

/-- Definitional equality for `PaperLib.HomotopicalAlgebra.planarSchurObj`. -/
lemma planarSchurObj_def (arity : ι → ℕ) (M : ι → C) (X : C) :
    planarSchurObj arity M X = ∐ fun i ↦ M i ⊗ tensorPow X (arity i) :=
  rfl

/-- Morphism action
$\coprod_{i \in \iota} (\mathrm{id}_{M(i)} \otimes f^{\otimes \mathrm{arity}(i)})$ of the planar
operadic Schur functor on $f : X \to Y$. -/
@[expose]
noncomputable def planarSchurMap (arity : ι → ℕ) (M : ι → C) {X Y : C} (f : X ⟶ Y) :
    planarSchurObj arity M X ⟶ planarSchurObj arity M Y :=
  Limits.Sigma.map fun i ↦ M i ◁ tensorPowMap f (arity i)

/-- Definitional equality for `PaperLib.HomotopicalAlgebra.planarSchurMap`. -/
lemma planarSchurMap_def (arity : ι → ℕ) (M : ι → C) {X Y : C} (f : X ⟶ Y) :
    planarSchurMap arity M f = Limits.Sigma.map fun i ↦ M i ◁ tensorPowMap f (arity i) :=
  rfl

/-- Restriction of `planarSchurMap arity M f` along the `i`-th coproduct summand inclusion. -/
@[simp, reassoc, grind =]
lemma ι_planarSchurMap (arity : ι → ℕ) (M : ι → C) {X Y : C} (f : X ⟶ Y) (i : ι) :
    Sigma.ι (fun j ↦ M j ⊗ tensorPow X (arity j)) i ≫ planarSchurMap arity M f =
      (M i ◁ tensorPowMap f (arity i)) ≫ Sigma.ι (fun j ↦ M j ⊗ tensorPow Y (arity j)) i :=
  Limits.Sigma.ι_map _ i

/-- `planarSchurMap` preserves identity morphisms. -/
@[simp, grind =]
lemma planarSchurMap_id (arity : ι → ℕ) (M : ι → C) (X : C) :
    planarSchurMap arity M (𝟙 X) = 𝟙 (planarSchurObj arity M X) := by
  apply Limits.Sigma.hom_ext
  intro i
  simp

/-- `planarSchurMap` preserves composition of morphisms. -/
@[simp, reassoc, grind =]
lemma planarSchurMap_comp (arity : ι → ℕ) (M : ι → C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    planarSchurMap arity M (f ≫ g) = planarSchurMap arity M f ≫ planarSchurMap arity M g := by
  apply Limits.Sigma.hom_ext
  intro i
  rw [ι_planarSchurMap, ι_planarSchurMap_assoc, ι_planarSchurMap, tensorPowMap_comp,
    whiskerLeft_comp_assoc]

/-- The planar operadic Schur endofunctor `C ⥤ C` sending $X$ to
$\coprod_{i \in \iota} M(i) \otimes X^{\otimes \mathrm{arity}(i)}$. -/
@[expose]
noncomputable def planarSchurFunctor (arity : ι → ℕ) (M : ι → C) : C ⥤ C where
  obj := planarSchurObj arity M
  map := planarSchurMap arity M

/-- Definitional equality for `PaperLib.HomotopicalAlgebra.planarSchurFunctor`. -/
lemma planarSchurFunctor_def (arity : ι → ℕ) (M : ι → C) :
    planarSchurFunctor arity M =
      { obj := planarSchurObj arity M
        map := planarSchurMap arity M } :=
  rfl

/-- Object evaluation of `planarSchurFunctor arity M` at `X`. -/
@[simp, grind =]
lemma planarSchurFunctor_obj (arity : ι → ℕ) (M : ι → C) (X : C) :
    (planarSchurFunctor arity M).obj X = planarSchurObj arity M X :=
  rfl

/-- Morphism action of `planarSchurFunctor arity M` on `f : X ⟶ Y`. -/
@[simp, grind =]
lemma planarSchurFunctor_map (arity : ι → ℕ) (M : ι → C) {X Y : C} (f : X ⟶ Y) :
    (planarSchurFunctor arity M).map f = planarSchurMap arity M f :=
  rfl

/-- Component at $X$ of the natural transformation between planar Schur functors induced by a
family of coefficient morphisms $\alpha_i : M(i) \to N(i)$. -/
@[expose]
noncomputable def planarSchurNatTransApp (arity : ι → ℕ) {M N : ι → C}
    (α : ∀ i, M i ⟶ N i) (X : C) :
    planarSchurObj arity M X ⟶ planarSchurObj arity N X :=
  Limits.Sigma.map fun i ↦ α i ▷ tensorPow X (arity i)

/-- Definitional equality for `PaperLib.HomotopicalAlgebra.planarSchurNatTransApp`. -/
lemma planarSchurNatTransApp_def (arity : ι → ℕ) {M N : ι → C}
    (α : ∀ i, M i ⟶ N i) (X : C) :
    planarSchurNatTransApp arity α X =
      Limits.Sigma.map fun i ↦ α i ▷ tensorPow X (arity i) :=
  rfl

/-- Restriction of `planarSchurNatTransApp arity α X` along the `i`-th coproduct summand. -/
@[simp, reassoc, grind =]
lemma ι_planarSchurNatTransApp (arity : ι → ℕ) {M N : ι → C} (α : ∀ i, M i ⟶ N i)
    (X : C) (i : ι) :
    Sigma.ι (fun j ↦ M j ⊗ tensorPow X (arity j)) i ≫ planarSchurNatTransApp arity α X =
      (α i ▷ tensorPow X (arity i)) ≫ Sigma.ι (fun j ↦ N j ⊗ tensorPow X (arity j)) i :=
  Limits.Sigma.ι_map _ i

/-- `planarSchurNatTransApp` preserves identity coefficient morphisms. -/
@[simp, grind =]
lemma planarSchurNatTransApp_id (arity : ι → ℕ) (M : ι → C) (X : C) :
    planarSchurNatTransApp arity (fun i ↦ 𝟙 (M i)) X = 𝟙 (planarSchurObj arity M X) := by
  apply Limits.Sigma.hom_ext
  intro i
  simp

/-- `planarSchurNatTransApp` preserves compositions of coefficient morphisms. -/
@[simp, reassoc]
lemma planarSchurNatTransApp_comp (arity : ι → ℕ) {L M N : ι → C}
    (α : ∀ i, L i ⟶ M i) (β : ∀ i, M i ⟶ N i) (X : C) :
    planarSchurNatTransApp arity (fun i ↦ α i ≫ β i) X =
      planarSchurNatTransApp arity α X ≫ planarSchurNatTransApp arity β X := by
  apply Limits.Sigma.hom_ext
  intro i
  rw [ι_planarSchurNatTransApp, ι_planarSchurNatTransApp_assoc, ι_planarSchurNatTransApp,
    comp_whiskerRight_assoc]

/-- Natural transformation `planarSchurFunctor arity M ⟶ planarSchurFunctor arity N` induced by a
family of coefficient morphisms $\alpha_i : M(i) \to N(i)$ via right whiskering
$\alpha_i \triangleright X^{\otimes \mathrm{arity}(i)}$ on each summand. -/
@[expose]
noncomputable def planarSchurNatTrans (arity : ι → ℕ) {M N : ι → C}
    (α : ∀ i, M i ⟶ N i) :
    planarSchurFunctor arity M ⟶ planarSchurFunctor arity N where
  app := planarSchurNatTransApp arity α
  naturality {_ _} f := by
    apply Limits.Sigma.hom_ext
    intro i
    simp only [planarSchurFunctor_obj, planarSchurFunctor_map, ι_planarSchurMap_assoc,
      ι_planarSchurNatTransApp, ι_planarSchurNatTransApp_assoc, ι_planarSchurMap,
      whisker_exchange_assoc]

/-- Definitional equality characterizing the components of
`PaperLib.HomotopicalAlgebra.planarSchurNatTrans`. -/
lemma planarSchurNatTrans_def (arity : ι → ℕ) {M N : ι → C} (α : ∀ i, M i ⟶ N i) :
    (planarSchurNatTrans arity α).app = planarSchurNatTransApp arity α :=
  rfl

/-- Component of `planarSchurNatTrans arity α` at an object `X : C`. -/
@[simp, grind =]
lemma planarSchurNatTrans_app (arity : ι → ℕ) {M N : ι → C} (α : ∀ i, M i ⟶ N i) (X : C) :
    (planarSchurNatTrans arity α).app X = planarSchurNatTransApp arity α X :=
  rfl

/-- Functoriality of `planarSchurNatTrans` on identity coefficient morphisms. -/
@[simp, grind =]
lemma planarSchurNatTrans_id (arity : ι → ℕ) (M : ι → C) :
    planarSchurNatTrans arity (fun i ↦ 𝟙 (M i)) = 𝟙 (planarSchurFunctor arity M) := by
  ext X
  simp

/-- Functoriality of `planarSchurNatTrans` on compositions of coefficient morphisms. -/
@[simp]
lemma planarSchurNatTrans_comp (arity : ι → ℕ) {L M N : ι → C}
    (α : ∀ i, L i ⟶ M i) (β : ∀ i, M i ⟶ N i) :
    planarSchurNatTrans arity (fun i ↦ α i ≫ β i) =
      planarSchurNatTrans arity α ≫ planarSchurNatTrans arity β := by
  ext X
  simp

end PlanarSchurFunctor

section GradedSpecializations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Planar Schur object indexed by a subset $I \subseteq \mathbb{N}$ of arities. -/
noncomputable abbrev subsetPlanarSchurObj (I : Set ℕ) [HasCoproductsOfShape I C]
    (M : I → C) (X : C) : C :=
  planarSchurObj Subtype.val M X

/-- Planar Schur morphism indexed by a subset $I \subseteq \mathbb{N}$ of arities. -/
noncomputable abbrev subsetPlanarSchurMap (I : Set ℕ) [HasCoproductsOfShape I C]
    (M : I → C) {X Y : C} (f : X ⟶ Y) :
    subsetPlanarSchurObj I M X ⟶ subsetPlanarSchurObj I M Y :=
  planarSchurMap Subtype.val M f

/-- Planar Schur endofunctor indexed by a subset $I \subseteq \mathbb{N}$ of arities, matching
$\coprod_{n \in I} M(n) \otimes X^{\otimes n}$. -/
noncomputable abbrev subsetPlanarSchurFunctor (I : Set ℕ) [HasCoproductsOfShape I C]
    (M : I → C) : C ⥤ C :=
  planarSchurFunctor Subtype.val M

/-- Full $\mathbb{N}$-graded planar Schur object $\coprod_{n \in \mathbb{N}} M(n) \otimes
X^{\otimes n}$. -/
noncomputable abbrev gradedPlanarSchurObj [HasCoproductsOfShape ℕ C]
    (M : ℕ → C) (X : C) : C :=
  planarSchurObj id M X

/-- Full $\mathbb{N}$-graded planar Schur morphism $\coprod_{n \in \mathbb{N}} (\mathrm{id}_{M(n)}
\otimes f^{\otimes n})$. -/
noncomputable abbrev gradedPlanarSchurMap [HasCoproductsOfShape ℕ C]
    (M : ℕ → C) {X Y : C} (f : X ⟶ Y) :
    gradedPlanarSchurObj M X ⟶ gradedPlanarSchurObj M Y :=
  planarSchurMap id M f

/-- Full $\mathbb{N}$-graded planar Schur endofunctor `C ⥤ C` sending $X$ to
$\coprod_{n \in \mathbb{N}} M(n) \otimes X^{\otimes n}$. -/
noncomputable abbrev gradedPlanarSchurFunctor [HasCoproductsOfShape ℕ C]
    (M : ℕ → C) : C ⥤ C :=
  planarSchurFunctor id M

end GradedSpecializations

section InitialEvaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasInitial C]

/-- In a monoidal category where tensoring preserves initial objects, every positive tensor power
$(\bot_{\mathcal{C}})^{\otimes n}$ ($n \ge 1$) of the initial object is initial. -/
noncomputable def isInitialTensorPowOfPos [TensorPreservesInitial C] :
    ∀ {n : ℕ}, 1 ≤ n → IsInitial (tensorPow (⊥_ C) n)
  | 0, hn => absurd hn (Nat.not_succ_le_zero 0)
  | k + 1, _ => TensorPreservesInitial.isInitialTensorRight (tensorPow (⊥_ C) k) initialIsInitial

/-- In a monoidal category where tensoring preserves initial objects, any positive-arity Schur
summand $W \otimes (\bot_{\mathcal{C}})^{\otimes n}$ ($n \ge 1$) is initial. -/
noncomputable def isInitialSummandOfPos [TensorPreservesInitial C]
    (W : C) {n : ℕ} (hn : 1 ≤ n) : IsInitial (W ⊗ tensorPow (⊥_ C) n) :=
  TensorPreservesInitial.isInitialTensorLeft W (isInitialTensorPowOfPos hn)

/-- When every arity is positive ($\mathrm{arity}(i) \ge 1$) and $\otimes$ preserves initial
objects, evaluating `planarSchurObj arity M` at `⊥_ C` yields an initial object. -/
noncomputable def isInitialPlanarSchurObjOfPos {ι : Type w} [HasCoproductsOfShape ι C]
    [TensorPreservesInitial C] (arity : ι → ℕ) (M : ι → C) (hpos : ∀ i, 1 ≤ arity i) :
    IsInitial (planarSchurObj arity M (⊥_ C)) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ Sigma.desc fun i ↦ (isInitialSummandOfPos (M i) (hpos i)).to Y)
    (fun Y m ↦ Sigma.hom_ext m
      (Sigma.desc fun i ↦ (isInitialSummandOfPos (M i) (hpos i)).to Y)
      fun i ↦ (isInitialSummandOfPos (M i) (hpos i)).hom_ext _ _)

/-- Any positive-arity planar Schur object evaluated at `⊥_ C` admits a unique morphism to every
object `Y : C` via `isInitialPlanarSchurObjOfPos`. -/
theorem subsingleton_planarSchurObj_bot_hom_of_pos {ι : Type w} [HasCoproductsOfShape ι C]
    [TensorPreservesInitial C] (arity : ι → ℕ) (M : ι → C) (hpos : ∀ i, 1 ≤ arity i) (Y : C) :
    Subsingleton (planarSchurObj arity M (⊥_ C) ⟶ Y) :=
  ⟨fun _ _ ↦ (isInitialPlanarSchurObjOfPos arity M hpos).hom_ext _ _⟩

/-- Forward projection `planarSchurObj id M (⊥_ C) ⟶ M 0` collapsing the nullary summand via the
right unitor `ρ_ (M 0)` and all positive-arity summands via initiality. -/
@[expose]
noncomputable def planarSchurInitialHom [HasCoproductsOfShape ℕ C]
    [TensorPreservesInitial C] (M : ℕ → C) :
    planarSchurObj id M (⊥_ C) ⟶ M 0 :=
  Sigma.desc fun n ↦
    match n with
    | 0 => (ρ_ (M 0)).hom
    | k + 1 => (isInitialSummandOfPos (M (k + 1)) (Nat.succ_pos k)).to (M 0)

/-- Definitional equality for `PaperLib.HomotopicalAlgebra.planarSchurInitialHom`. -/
lemma planarSchurInitialHom_def [HasCoproductsOfShape ℕ C]
    [TensorPreservesInitial C] (M : ℕ → C) :
    planarSchurInitialHom M =
      Sigma.desc fun n ↦
        match n with
        | 0 => (ρ_ (M 0)).hom
        | k + 1 => (isInitialSummandOfPos (M (k + 1)) (Nat.succ_pos k)).to (M 0) :=
  rfl

/-- On the nullary summand, `planarSchurInitialHom M` restricts to the right unitor
`(ρ_ (M 0)).hom`. -/
@[simp, reassoc, grind =]
lemma ι_zero_planarSchurInitialHom [HasCoproductsOfShape ℕ C]
    [TensorPreservesInitial C] (M : ℕ → C) :
    Sigma.ι (fun n ↦ M n ⊗ tensorPow (⊥_ C) n) 0 ≫ planarSchurInitialHom M = (ρ_ (M 0)).hom :=
  Sigma.ι_comp_desc _ 0

/-- On each positive-arity summand `k + 1`, `planarSchurInitialHom M` restricts to the unique
morphism from the initial summand `M (k + 1) ⊗ (⊥_ C)^{⊗ (k + 1)}` to `M 0`. -/
@[simp, reassoc, grind =]
lemma ι_succ_planarSchurInitialHom [HasCoproductsOfShape ℕ C]
    [TensorPreservesInitial C] (M : ℕ → C) (k : ℕ) :
    Sigma.ι (fun n ↦ M n ⊗ tensorPow (⊥_ C) n) (k + 1) ≫ planarSchurInitialHom M =
      (isInitialSummandOfPos (M (k + 1)) (Nat.succ_pos k)).to (M 0) :=
  Sigma.ι_comp_desc _ (k + 1)

/-- Canonical inclusion `M 0 ⟶ planarSchurObj id M (⊥_ C)` into the nullary summand via
`(ρ_ (M 0)).inv`. -/
@[expose]
noncomputable def planarSchurInitialInv [HasCoproductsOfShape ℕ C] (M : ℕ → C) :
    M 0 ⟶ planarSchurObj id M (⊥_ C) :=
  (ρ_ (M 0)).inv ≫ Sigma.ι (fun n ↦ M n ⊗ tensorPow (⊥_ C) n) 0

/-- Definitional equality for `PaperLib.HomotopicalAlgebra.planarSchurInitialInv`. -/
lemma planarSchurInitialInv_def [HasCoproductsOfShape ℕ C] (M : ℕ → C) :
    planarSchurInitialInv M =
      (ρ_ (M 0)).inv ≫ Sigma.ι (fun n ↦ M n ⊗ tensorPow (⊥_ C) n) 0 :=
  rfl

/-- Canonical isomorphism $\coprod_{n \in \mathbb{N}} M(n) \otimes (\bot_{\mathcal{C}})^{\otimes n}
\cong M(0)$ when $\otimes$ preserves initial objects: all positive-arity summands vanish into
initial objects and the nullary summand identifies with $M(0) \otimes \mathbb{I} \cong M(0)$. -/
@[expose]
noncomputable def planarSchurInitialIso [HasCoproductsOfShape ℕ C]
    [TensorPreservesInitial C] (M : ℕ → C) :
    planarSchurObj id M (⊥_ C) ≅ M 0 where
  hom := planarSchurInitialHom M
  inv := planarSchurInitialInv M
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    intro n
    rcases n with _ | k
    · change Sigma.ι (fun n ↦ M n ⊗ tensorPow (⊥_ C) n) 0 ≫ _ = _
      rw [ι_zero_planarSchurInitialHom_assoc, planarSchurInitialInv_def, Iso.hom_inv_id_assoc,
        Category.comp_id]
      rfl
    · exact (isInitialSummandOfPos (M (k + 1)) (Nat.succ_pos k)).hom_ext _ _
  inv_hom_id := by
    rw [planarSchurInitialInv_def, Category.assoc, ι_zero_planarSchurInitialHom, Iso.inv_hom_id]

/-- The forward morphism of `planarSchurInitialIso M` is `planarSchurInitialHom M`. -/
@[simp, grind =]
lemma planarSchurInitialIso_hom [HasCoproductsOfShape ℕ C]
    [TensorPreservesInitial C] (M : ℕ → C) :
    (planarSchurInitialIso M).hom = planarSchurInitialHom M :=
  rfl

/-- The inverse morphism of `planarSchurInitialIso M` is `planarSchurInitialInv M`. -/
@[simp, grind =]
lemma planarSchurInitialIso_inv [HasCoproductsOfShape ℕ C]
    [TensorPreservesInitial C] (M : ℕ → C) :
    (planarSchurInitialIso M).inv = planarSchurInitialInv M :=
  rfl

end InitialEvaluation

section CofibrancyPreservation

private lemma mem_sigmaMap {C : Type u} [Category.{v} C] {W : MorphismProperty C} {ι : Type w}
    [W.IsStableUnderCoproductsOfShape ι]
    {X₁ X₂ : ι → C} [HasCoproduct X₁] [HasCoproduct X₂]
    (f : ∀ i, X₁ i ⟶ X₂ i) (hf : ∀ i, W (f i)) :
    W (Limits.Sigma.map f) :=
  MorphismProperty.colimMap
    (X := Discrete.functor X₁) (Y := Discrete.functor X₂)
    (Discrete.natTrans fun j ↦ f j.as) (fun ⟨i⟩ ↦ hf i)

private noncomputable def isInitialSigmaObj {C : Type u} [Category.{v} C]
    {ι : Type w} {F : ι → C} [HasCoproduct F]
    (hF : ∀ i, IsInitial (F i)) : IsInitial (∐ F) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ Sigma.desc fun i ↦ (hF i).to Y)
    (fun Y m ↦ Sigma.hom_ext m
      (Sigma.desc fun i ↦ (hF i).to Y)
      fun i ↦ (hF i).hom_ext _ _)

section Cofibrations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]
  [HasInitial C] [TensorPreservesInitial C]
  {ι : Type w} [HasCoproductsOfShape ι C]
  [CategoryWithCofibrations C] [(cofibrations C).RespectsIso]
  [(cofibrations C).IsStableUnderCoproductsOfShape ι] [HasMonoidalCofibrations C]

/-- **Planar Schur Morphism Cofibrancy**: if every coefficient $M(i)$ is cofibrant and
$f : X \to Y$ is a cofibration with cofibrant domain $X$, then `planarSchurMap arity M f` is a
cofibration (without requiring the monoidal unit `𝟙_ C` to be cofibrant). -/
theorem cofibration_planarSchurMap [(cofibrations C).IsMultiplicative]
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [Cofibration f] :
    Cofibration (planarSchurMap arity M f) := by
  rw [planarSchurMap_def, cofibration_iff]
  refine mem_sigmaMap (fun i ↦ M i ◁ tensorPowMap f (arity i)) fun i ↦ ?_
  have : IsCofibrant (M i) := hM i
  have : Cofibration (tensorPowMap f (arity i)) := cofibration_tensorPowMap f (arity i)
  exact (cofibration_iff _).mp inferInstance

/-- Functorial form of `cofibration_planarSchurMap` for `(planarSchurFunctor arity M).map f`. -/
theorem cofibration_planarSchurFunctor_map [(cofibrations C).IsMultiplicative]
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [Cofibration f] :
    Cofibration ((planarSchurFunctor arity M).map f) :=
  cofibration_planarSchurMap arity M hM f

private lemma isCofibrant_planarSchurObj_of_forall
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    (X : C) (hpow : ∀ i, IsCofibrant (tensorPow X (arity i))) :
    IsCofibrant (planarSchurObj arity M X) := by
  let initMap : (∐ fun _ : ι ↦ ⊥_ C) ⟶ planarSchurObj arity M X :=
    Limits.Sigma.map fun i ↦ initial.to (M i ⊗ tensorPow X (arity i))
  have hInit : IsInitial (∐ fun _ : ι ↦ ⊥_ C) := isInitialSigmaObj fun _ ↦ initialIsInitial
  refine (isCofibrant_iff_of_isInitial initMap hInit).2 ?_
  rw [cofibration_iff]
  refine mem_sigmaMap (fun i ↦ initial.to (M i ⊗ tensorPow X (arity i))) fun i ↦ ?_
  have : IsCofibrant (M i) := hM i
  have : IsCofibrant (tensorPow X (arity i)) := hpow i
  exact (cofibration_iff _).mp (isCofibrant_tensorObj (M i) (tensorPow X (arity i)))

/-- **Planar Schur Object Cofibrancy**: if the monoidal unit `𝟙_ C`, every coefficient $M(i)$, and
$X$ are cofibrant, then `planarSchurObj arity M X` is cofibrant in `C`. -/
theorem isCofibrant_planarSchurObj [IsCofibrant (𝟙_ C)]
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    (X : C) [IsCofibrant X] :
    IsCofibrant (planarSchurObj arity M X) :=
  isCofibrant_planarSchurObj_of_forall arity M hM X fun i ↦ isCofibrant_tensorPow X (arity i)

/-- **Positive-Arity Planar Schur Object Cofibrancy**: if every arity satisfies
$\mathrm{arity}(i) \ge 1$, every coefficient $M(i)$ is cofibrant, and $X$ is cofibrant, then
`planarSchurObj arity M X` is cofibrant without requiring `IsCofibrant (𝟙_ C)`. -/
theorem isCofibrant_planarSchurObj_of_pos
    (arity : ι → ℕ) (M : ι → C) (hpos : ∀ i, 1 ≤ arity i) (hM : ∀ i, IsCofibrant (M i))
    (X : C) [IsCofibrant X] :
    IsCofibrant (planarSchurObj arity M X) :=
  isCofibrant_planarSchurObj_of_forall arity M hM X fun i ↦
    isCofibrant_tensorPow_of_pos X (hpos i)

/-- **Coefficient Morphism Cofibrancy**: if $\alpha_i : M(i) \to N(i)$ is a cofibration for every
$i \in \iota$ and both `𝟙_ C` and $X$ are cofibrant, then `planarSchurNatTransApp arity α X` is a
cofibration. -/
theorem cofibration_planarSchurNatTransApp [IsCofibrant (𝟙_ C)]
    (arity : ι → ℕ) {M N : ι → C} (α : ∀ i, M i ⟶ N i) (hα : ∀ i, Cofibration (α i))
    (X : C) [IsCofibrant X] :
    Cofibration (planarSchurNatTransApp arity α X) := by
  rw [planarSchurNatTransApp_def, cofibration_iff]
  refine mem_sigmaMap (fun i ↦ α i ▷ tensorPow X (arity i)) fun i ↦ ?_
  have : Cofibration (α i) := hα i
  have : IsCofibrant (tensorPow X (arity i)) := isCofibrant_tensorPow X (arity i)
  exact (cofibration_iff _).mp inferInstance

/-- Natural-transformation form of `cofibration_planarSchurNatTransApp` for
`(planarSchurNatTrans arity α).app X`. -/
theorem cofibration_planarSchurNatTrans_app [IsCofibrant (𝟙_ C)]
    (arity : ι → ℕ) {M N : ι → C} (α : ∀ i, M i ⟶ N i) (hα : ∀ i, Cofibration (α i))
    (X : C) [IsCofibrant X] :
    Cofibration ((planarSchurNatTrans arity α).app X) :=
  cofibration_planarSchurNatTransApp arity α hα X

end Cofibrations

section GradedCofibrationSpecializations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]
  [HasInitial C] [TensorPreservesInitial C]
  [CategoryWithCofibrations C] [(cofibrations C).IsMultiplicative]
  [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]

/-- Specialization of `cofibration_planarSchurMap` to subset-graded planar Schur functors
`subsetPlanarSchurFunctor I M` and `subsetPlanarSchurMap I M` for $I \subseteq \mathbb{N}$. -/
theorem cofibration_subsetPlanarSchurFunctor_map
    (I : Set ℕ) [HasCoproductsOfShape I C] [(cofibrations C).IsStableUnderCoproductsOfShape I]
    (M : I → C) (hM : ∀ i : I, IsCofibrant (M i))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [Cofibration f] :
    Cofibration ((subsetPlanarSchurFunctor I M).map f) ∧
      Cofibration (subsetPlanarSchurMap I M f) :=
  ⟨cofibration_planarSchurMap Subtype.val M hM f,
    cofibration_planarSchurMap Subtype.val M hM f⟩

/-- Specialization of `isCofibrant_planarSchurObj` and `cofibration_planarSchurMap` to full
`ℕ`-graded planar Schur functors `gradedPlanarSchurFunctor M` and `gradedPlanarSchurMap M`. -/
theorem isCofibrant_gradedPlanarSchurFunctor_obj
    [HasCoproductsOfShape ℕ C] [(cofibrations C).IsStableUnderCoproductsOfShape ℕ]
    [IsCofibrant (𝟙_ C)] (M : ℕ → C) (hM : ∀ n : ℕ, IsCofibrant (M n))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [Cofibration f] :
    IsCofibrant ((gradedPlanarSchurFunctor M).obj X) ∧
      Cofibration (gradedPlanarSchurMap M f) :=
  ⟨isCofibrant_planarSchurObj id M hM X, cofibration_planarSchurMap id M hM f⟩

end GradedCofibrationSpecializations

section TrivialCofibrations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]
  [HasInitial C] [TensorPreservesInitial C]
  {ι : Type w} [HasCoproductsOfShape ι C]
  [CategoryWithCofibrations C] [(cofibrations C).IsMultiplicative] [(cofibrations C).RespectsIso]
  [CategoryWithWeakEquivalences C] [(weakEquivalences C).IsMultiplicative]
  [(weakEquivalences C).RespectsIso] [(weakEquivalences C).IsStableUnderCoproductsOfShape ι]
  [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]

/-- **Planar Schur Trivial-Cofibration Weak-Equivalence Preservation**: if every coefficient $M(i)$
is cofibrant and $f : X \to Y$ is a trivial cofibration with cofibrant domain $X$, then
`planarSchurMap arity M f` is a weak equivalence. -/
theorem weakEquivalence_planarSchurMap
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [Cofibration f] [WeakEquivalence f] :
    WeakEquivalence (planarSchurMap arity M f) := by
  rw [planarSchurMap_def, weakEquivalence_iff]
  refine mem_sigmaMap (fun i ↦ M i ◁ tensorPowMap f (arity i)) fun i ↦ ?_
  have : IsCofibrant (M i) := hM i
  have : Cofibration (tensorPowMap f (arity i)) := cofibration_tensorPowMap f (arity i)
  have : WeakEquivalence (tensorPowMap f (arity i)) := weakEquivalence_tensorPowMap f (arity i)
  exact (weakEquivalence_iff _).mp inferInstance

/-- If every coefficient $M(i)$ is cofibrant and $f : X \to Y$ is a trivial cofibration with
cofibrant domain $X$, then `planarSchurMap arity M f` belongs to `trivialCofibrations C`. -/
theorem mem_trivialCofibrations_planarSchurMap [(cofibrations C).IsStableUnderCoproductsOfShape ι]
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [Cofibration f] [WeakEquivalence f] :
    trivialCofibrations C (planarSchurMap arity M f) := by
  have : Cofibration (planarSchurMap arity M f) := cofibration_planarSchurMap arity M hM f
  have : WeakEquivalence (planarSchurMap arity M f) := weakEquivalence_planarSchurMap arity M hM f
  exact mem_trivialCofibrations (planarSchurMap arity M f)

end TrivialCofibrations

section MonadAlgebraBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]
  [HasInitial C] [TensorPreservesInitial C]
  {ι : Type w} [HasCoproductsOfShape ι C]
  [CategoryWithCofibrations C] [(cofibrations C).RespectsIso]
  [(cofibrations C).IsStableUnderCoproductsOfShape ι] [HasMonoidalCofibrations C]
  [IsCofibrant (𝟙_ C)]

/-- **Free Monad-Algebra Underlying Cofibrancy (Up to Natural Isomorphism)**: for any monad
`T : Monad C` whose underlying endofunctor `T.toFunctor` is naturally isomorphic to
`planarSchurFunctor arity M` with cofibrant coefficients $M(i)$, the free `T`-algebra on any
cofibrant object $X$ has cofibrant underlying carrier in `C`. -/
theorem isCofibrant_monadFreeObj_of_planarSchurIso
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    (T : Monad C) (e : T.toFunctor ≅ planarSchurFunctor arity M)
    (X : C) [IsCofibrant X] :
    IsCofibrant ((Monad.forget T).obj ((Monad.free T).obj X)) := by
  have hSchur : cofibrations C (initial.to (planarSchurObj arity M X)) :=
    (cofibration_iff _).mp (isCofibrant_planarSchurObj arity M hM X)
  have heq : 𝟙 (⊥_ C) ≫ initial.to (T.obj X) =
      initial.to (planarSchurObj arity M X) ≫ (e.app X).inv :=
    initialIsInitial.hom_ext _ _
  have hT : cofibrations C (initial.to (T.obj X)) :=
    ((cofibrations C).arrow_mk_iso_iff (Arrow.isoMk (Iso.refl (⊥_ C)) (e.app X).symm heq)).1 hSchur
  exact (cofibration_iff _).2 hT

/-- **Free Monad-Algebra Underlying Cofibrancy (Strict Equality)**: specialization of
`isCofibrant_monadFreeObj_of_planarSchurIso` when `T.toFunctor = planarSchurFunctor arity M`. -/
theorem isCofibrant_monadFreeObj_of_planarSchurEq
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    (T : Monad C) (hT : T.toFunctor = planarSchurFunctor arity M)
    (X : C) [IsCofibrant X] :
    IsCofibrant ((Monad.forget T).obj ((Monad.free T).obj X)) :=
  isCofibrant_monadFreeObj_of_planarSchurIso arity M hM T (eqToIso hT) X

/-- **Simultaneous Transferred and Underlying Cofibrancy of Free Schur-Monad Algebras**: when
`(cofibrations C, trivialFibrations C)` is a weak factorization system on `C` and `T : Monad C` has
underlying endofunctor naturally isomorphic to `planarSchurFunctor arity M` with cofibrant
coefficients, the free `T`-algebra `(Monad.free T).obj X` on any cofibrant $X$ is both
right-transferred cofibrant along `Monad.forget T` and underlying-cofibrant in `C`. -/
theorem isCofibrant_and_isTransferredCofibrant_monadFreeObj_of_planarSchurIso
    [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [MorphismProperty.IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    (arity : ι → ℕ) (M : ι → C) (hM : ∀ i, IsCofibrant (M i))
    (T : Monad C) (e : T.toFunctor ≅ planarSchurFunctor arity M)
    (X : C) [IsCofibrant X] :
    IsTransferredCofibrant (Monad.forget T) ((Monad.free T).obj X) ∧
      IsCofibrant ((Monad.forget T).obj ((Monad.free T).obj X)) :=
  ⟨isTransferredCofibrant_monadFreeObj_of_isCofibrant T X,
    isCofibrant_monadFreeObj_of_planarSchurIso arity M hM T e X⟩

end MonadAlgebraBridge

end CofibrancyPreservation

section MonoTypeWitnesses

attribute [local instance] monoCategoryWithCofibrations isoCategoryWithWeakEquivalences

private local instance instHasMonoidalCofibrationsType : HasMonoidalCofibrations Type :=
  hasMonoidalCofibrations_type

private local instance instHasMonoidalTrivialCofibrationsType :
    HasMonoidalTrivialCofibrations Type :=
  hasMonoidalTrivialCofibrations_type

private local instance instIsMultiplicativeCofibrationsType :
    (cofibrations Type).IsMultiplicative :=
  inferInstanceAs (MorphismProperty.monomorphisms Type).IsMultiplicative

private local instance instRespectsIsoCofibrationsType :
    (cofibrations Type).RespectsIso :=
  inferInstanceAs (MorphismProperty.monomorphisms Type).RespectsIso

private local instance instIsStableUnderCoproductsUnitCofibrationsType :
    (cofibrations Type).IsStableUnderCoproductsOfShape Unit :=
  inferInstanceAs ((MorphismProperty.monomorphisms Type).IsStableUnderCoproductsOfShape Unit)

private local instance instIsMultiplicativeWeakEquivalencesType :
    (weakEquivalences Type).IsMultiplicative :=
  inferInstanceAs (MorphismProperty.isomorphisms Type).IsMultiplicative

private local instance instRespectsIsoWeakEquivalencesType :
    (weakEquivalences Type).RespectsIso :=
  inferInstanceAs (MorphismProperty.isomorphisms Type).RespectsIso

private local instance instIsStableUnderCoproductsUnitWeakEquivalencesType :
    (weakEquivalences Type).IsStableUnderCoproductsOfShape Unit :=
  inferInstanceAs ((MorphismProperty.isomorphisms Type).IsStableUnderCoproductsOfShape Unit)

/-- Active nontriviality witness: `planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ Bool) Bool` is a
`Nontrivial` carrier in `Type`. -/
theorem nontrivial_planarSchurObj_bool :
    Nontrivial (planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ Bool) Bool) := by
  let pt : Bool ⊗ tensorPow Bool 1 → planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ Bool) Bool :=
    Sigma.ι (fun _ : Unit ↦ Bool ⊗ tensorPow Bool 1) ()
  have hinj : Function.Injective pt :=
    Cofan.inj_injective_of_isColimit (coproductIsCoproduct _) ()
  let u0 : tensorPow Bool 0 := PUnit.unit
  refine ⟨pt (true, (true, u0)), pt (false, (true, u0)), fun h ↦ ?_⟩
  exact Bool.noConfusion (congrArg Prod.fst (hinj h))

/-- Active positive witness: `planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ Bool) Bool` is cofibrant
in `Type`. -/
theorem isCofibrant_planarSchurObj_bool :
    IsCofibrant (planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ Bool) Bool) := by
  have : IsCofibrant (Bool : Type) := isCofibrant_bool
  exact isCofibrant_planarSchurObj_of_pos (fun _ : Unit ↦ 1) (fun _ ↦ Bool)
    (fun _ ↦ le_rfl) (fun _ ↦ isCofibrant_bool) Bool

/-- Active positive witness: `planarSchurMap` preserves cofibrancy of `boolNotHom` on `Bool` in
`Type`. -/
theorem cofibration_planarSchurMap_boolNot :
    Cofibration (planarSchurMap (fun _ : Unit ↦ 1) (fun _ ↦ Bool) boolNotHom) := by
  have : IsCofibrant (Bool : Type) := isCofibrant_bool
  have : Cofibration boolNotHom := cofibration_boolNot
  exact cofibration_planarSchurMap (fun _ : Unit ↦ 1) (fun _ ↦ Bool)
    (fun _ ↦ isCofibrant_bool) boolNotHom

/-- Active positive witness: `planarSchurMap` preserves weak equivalences on the trivial
cofibration `boolNotHom` on `Bool`. -/
theorem weakEquivalence_planarSchurMap_boolNot :
    WeakEquivalence (planarSchurMap (fun _ : Unit ↦ 1) (fun _ ↦ Bool) boolNotHom) := by
  have : IsCofibrant (Bool : Type) := isCofibrant_bool
  have : Cofibration boolNotHom := cofibration_boolNot
  have : WeakEquivalence boolNotHom := weakEquivalence_boolNot
  exact weakEquivalence_planarSchurMap (fun _ : Unit ↦ 1) (fun _ ↦ Bool)
    (fun _ ↦ isCofibrant_bool) boolNotHom

/-- Negative separation witness: when `f = boolConstTrueHom` is not a cofibration, the induced
positive-arity planar Schur morphism with nonempty coefficient `Bool` is not a cofibration. -/
theorem not_cofibration_planarSchurMap_boolConstTrue :
    ¬ Cofibration (planarSchurMap (fun _ : Unit ↦ 1) (fun _ ↦ Bool) boolConstTrueHom) := by
  intro hcof
  rw [cofibration_type_iff] at hcof
  let ιB : Bool ⊗ tensorPow Bool 1 ⟶ planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ Bool) Bool :=
    Sigma.ι (fun _ : Unit ↦ Bool ⊗ tensorPow Bool 1) ()
  have hcomm : ιB ≫ planarSchurMap (fun _ : Unit ↦ 1) (fun _ ↦ Bool) boolConstTrueHom =
      (Bool ◁ tensorPowMap boolConstTrueHom 1) ≫ ιB :=
    ι_planarSchurMap (fun _ : Unit ↦ 1) (fun _ ↦ Bool) boolConstTrueHom ()
  have hmono_ι : Mono ιB :=
    (mono_iff_injective ιB).2 (Cofan.inj_injective_of_isColimit (coproductIsCoproduct _) ())
  have hmono_comp : Mono (ιB ≫ planarSchurMap (fun _ : Unit ↦ 1) (fun _ ↦ Bool) boolConstTrueHom) :=
    mono_comp _ _
  rw [hcomm] at hmono_comp
  have hinj : Function.Injective (Bool ◁ tensorPowMap boolConstTrueHom 1) :=
    (mono_iff_injective _).1 (mono_of_mono (Bool ◁ tensorPowMap boolConstTrueHom 1) ιB)
  let u0 : tensorPow Bool 0 := PUnit.unit
  have heq : (Bool ◁ tensorPowMap boolConstTrueHom 1) (true, (true, u0)) =
      (Bool ◁ tensorPowMap boolConstTrueHom 1) (true, (false, u0)) := by
    rw [tensorPowMap_one]
    rfl
  exact Bool.noConfusion (congrArg (fun q : Bool × (Bool × PUnit) ↦ q.2.1) (hinj heq))

end MonoTypeWitnesses

section CofiniteMonoWitness

/-- Cofibration structure on `Type` given by monomorphisms with finite complement
`(Set.range f)ᶜ.Finite`, whose cofibrant objects are precisely the `Finite` types (so `𝟙_ Type` and
`Bool` are cofibrant while `ℕ` is not). -/
@[expose, instance_reducible]
def cofiniteMonoCategoryWithCofibrations : CategoryWithCofibrations Type where
  cofibrations _ _ f := Mono f ∧ (Set.range f)ᶜ.Finite

/-- Definitional equality for `PaperLib.HomotopicalAlgebra.cofiniteMonoCategoryWithCofibrations`. -/
lemma cofiniteMonoCategoryWithCofibrations_def :
    cofiniteMonoCategoryWithCofibrations =
      { cofibrations := fun _ _ f ↦ Mono f ∧ (Set.range f)ᶜ.Finite } :=
  rfl

attribute [local instance] cofiniteMonoCategoryWithCofibrations

/-- Cofinite-complement monomorphisms in `Type` contain identities and are closed under
composition. -/
theorem isMultiplicative_cofiniteMono :
    (cofibrations Type).IsMultiplicative where
  id_mem X := ⟨inferInstance, by
    have hr : Set.range (𝟙 X) = Set.univ := Set.range_id
    rw [hr, Set.compl_univ]
    exact Set.finite_empty⟩
  comp_mem {_ _ _} f g hf hg := by
    have : Mono f := hf.1
    have : Mono g := hg.1
    refine ⟨mono_comp f g, ?_⟩
    have hsub : (Set.range (f ≫ g))ᶜ ⊆ (Set.range g)ᶜ ∪ g '' (Set.range f)ᶜ := by
      intro z hz
      by_cases hzg : z ∈ Set.range g
      · obtain ⟨y, rfl⟩ := hzg
        refine Or.inr ⟨y, fun hy ↦ hz ?_, rfl⟩
        obtain ⟨x, rfl⟩ := hy
        exact ⟨x, rfl⟩
      · exact Or.inl hzg
    exact (hg.2.union (hf.2.image g)).subset hsub

/-- Cofinite-complement monomorphisms in `Type` respect arrow isomorphisms. -/
theorem respectsIso_cofiniteMono :
    (cofibrations Type).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun f g e hf ↦ by
    have : Mono f.hom := hf.1
    have : IsIso e.inv.left := inferInstanceAs (IsIso ((Arrow.leftFunc.mapIso e.symm).hom))
    have : IsIso e.hom.right := inferInstanceAs (IsIso ((Arrow.rightFunc.mapIso e).hom))
    have hcomp_r : e.inv.right ≫ e.hom.right = 𝟙 g.right := by
      rw [← Arrow.comp_right, e.inv_hom_id, Arrow.id_right]
    have hfac : g.hom = e.inv.left ≫ f.hom ≫ e.hom.right := by
      have hw : e.inv.left ≫ f.hom = g.hom ≫ e.inv.right := e.inv.w
      rw [← Category.assoc, hw, Category.assoc, hcomp_r, Category.comp_id]
    have hmono_g : Mono g.hom := by
      rw [hfac]
      exact mono_comp e.inv.left (f.hom ≫ e.hom.right)
    refine ⟨hmono_g, ?_⟩
    have hsub : (Set.range g.hom)ᶜ ⊆ e.hom.right '' (Set.range f.hom)ᶜ := by
      intro z hz
      have hz_inv : e.hom.right (e.inv.right z) = z := ConcreteCategory.congr_hom hcomp_r z
      refine ⟨e.inv.right z, fun hy ↦ hz ?_, hz_inv⟩
      obtain ⟨x, hx⟩ := hy
      refine ⟨e.hom.left x, ?_⟩
      have h2 : g.hom (e.hom.left x) = e.hom.right (f.hom x) :=
        ConcreteCategory.congr_hom e.hom.w x
      rw [h2, hx, hz_inv]
    exact (hf.2.image e.hom.right).subset hsub

/-- Cofinite-complement monomorphisms in `Type` satisfy the pushout-product axiom
`HasMonoidalCofibrations Type`. -/
theorem hasMonoidalCofibrations_cofiniteMono :
    HasMonoidalCofibrations Type where
  cofibration_pushoutProduct {A B X Y} f g hf hg := by
    have : Mono f := hf.mem.1
    have : Mono g := hg.mem.1
    refine ⟨⟨mono_pushoutProduct_hom f g, ?_⟩⟩
    let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor Type) f g
    have hsub : (Set.range (Arrow.mk f □ Arrow.mk g).hom)ᶜ ⊆
        (Set.range f)ᶜ ×ˢ (Set.range g)ᶜ := by
      rintro ⟨b, y⟩ hby
      refine ⟨fun hb ↦ hby ?_, fun hy ↦ hby ?_⟩
      · obtain ⟨a, rfl⟩ := hb
        let pt : A ⊗ Y := (a, y)
        exact ⟨sq.inr pt, ConcreteCategory.congr_hom sq.inr_ι pt⟩
      · obtain ⟨x, rfl⟩ := hy
        let pt : B ⊗ X := (b, x)
        exact ⟨sq.inl pt, ConcreteCategory.congr_hom sq.inl_ι pt⟩
    exact (Set.Finite.prod hf.mem.2 hg.mem.2).subset hsub

/-- Cofinite-complement monomorphisms in `Type` are closed under `Unit`-indexed coproducts. -/
theorem isStableUnderCoproductsOfShape_unit_cofiniteMono :
    (cofibrations Type).IsStableUnderCoproductsOfShape Unit := by
  have : (cofibrations Type).RespectsIso := respectsIso_cofiniteMono
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ _ ?_
  intro X₁ X₂ _ _ f hf
  have : ∀ j, Mono (f j) := fun j ↦ (hf j).1
  refine ⟨inferInstance, ?_⟩
  have hsub : (Set.range (Limits.Sigma.map f))ᶜ ⊆
      Sigma.ι X₂ () '' (Set.range (f ()))ᶜ := by
    intro y hy
    obtain ⟨⟨⟩, y₀, rfl⟩ :=
      Cofan.inj_jointly_surjective_of_isColimit (coproductIsCoproduct X₂) y
    refine ⟨y₀, fun hx ↦ hy ?_, rfl⟩
    obtain ⟨x₀, rfl⟩ := hx
    exact ⟨Sigma.ι X₁ () x₀, ConcreteCategory.congr_hom (Limits.Sigma.ι_map f ()) x₀⟩
  exact ((hf ()).2.image _).subset hsub

/-- With respect to `cofiniteMonoCategoryWithCofibrations`, a type `X` is cofibrant if and only if
`X` is `Finite`. -/
lemma isCofibrant_cofiniteMono_iff (X : Type) :
    IsCofibrant X ↔ Finite X := by
  rw [isCofibrant_iff, cofibration_iff]
  change (Mono (initial.to X) ∧ (Set.range (initial.to X))ᶜ.Finite) ↔ Finite X
  have hempty : Set.range (initial.to X) = ∅ := by
    ext x
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro z
    exact (Types.initialIso.hom z).elim
  have hmono : Mono (initial.to X) := by
    rw [mono_iff_injective]
    intro z
    exact (Types.initialIso.hom z).elim
  rw [hempty, Set.compl_empty, Set.finite_univ_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmono, h⟩⟩

/-- Negative separation witness for coefficient cofibrancy: under
`cofiniteMonoCategoryWithCofibrations` (which satisfies all monoidal cofibration axioms with
cofibrant unit `PUnit` and cofibrant input `Bool`), replacing the coefficient by the
non-cofibrant object `ℕ` causes `planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ ℕ) Bool` to fail
cofibrancy. -/
theorem not_isCofibrant_planarSchurObj_cofiniteMono_nat :
    ¬ IsCofibrant (planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ ℕ) Bool) := by
  rw [isCofibrant_cofiniteMono_iff]
  intro hfin
  let inj : ℕ → planarSchurObj (fun _ : Unit ↦ 1) (fun _ ↦ ℕ) Bool :=
    fun n ↦ Sigma.ι (fun _ : Unit ↦ ℕ ⊗ tensorPow Bool 1) () (n, (true, PUnit.unit))
  have hinj : Function.Injective inj := by
    intro m n hmn
    have hpair := Cofan.inj_injective_of_isColimit (coproductIsCoproduct _) () hmn
    exact congrArg Prod.fst hpair
  have : Finite ℕ := Finite.of_injective inj hinj
  exact not_finite ℕ

end CofiniteMonoWitness

end PaperLib.HomotopicalAlgebra
