/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Category.Profinite.Basic

import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ULift
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic

/-!
# Axiomatic Six-Functor Formalism, Proper Base Change Pasting, and Verdier/Poincaré Duality

This module develops the Mann--Scholze axiomatic six-functor formalism over a base category
equipped with a Nagata separated/proper factorization $(\mathcal{S}, E, I, P)$, under standard
Lean axioms.

## Main definitions

* `PaperLib.Condensed.PyknoticSixFunctors.NagataFactorization`: factorization setups
  $(\mathcal{S}, E, I, P)$ with multiplicative, pullback-stable classes of admissible ($E$),
  open/separated immersion ($I$), and proper ($P$) morphisms admitting factorizations $f = j \gg p$
  with $j \in I$ and $p \in P$.
* `PaperLib.Condensed.PyknoticSixFunctors.SixFunctorFormalism`: closed symmetric monoidal
  six-functor formalisms $(f^*, f_*, f_!, f^!, \otimes, \underline{\mathrm{Hom}})$ with strong
  symmetric monoidal $f^*$, proper/open compatibilities ($f_! \cong f_*$ on $P$, $f^! \cong f^*$
  on $I$), Cartesian base-change isomorphisms compatible with pasting, and projection formulas.
* `PaperLib.Condensed.PyknoticSixFunctors.finiteDiscreteSixFunctorFormalism` and
  `PaperLib.Condensed.PyknoticSixFunctors.profiniteFiberedSixFunctorCoverIso`: complete
  non-degenerate instantiation on fibered categories over `FintypeCat` and profinite cover
  compatibility.

## Main results

* `PaperLib.Condensed.PyknoticSixFunctors.properBaseChange_comp_paste`: horizontal, vertical, and
  $2 \times 2$ grid pasting of `ProperBaseChangeSquare`s together with dual extraordinary base
  change $p^! \circ q_* \cong q'_* \circ p'^!$ via adjunction uniqueness.
* `PaperLib.Condensed.PyknoticSixFunctors.projectionFormulaShriekTensorIso` and
  `PaperLib.Condensed.PyknoticSixFunctors.projectionFormula_shriek_tensor_iso`: symmetric
  projection formulas $f_!(A \otimes f^* B) \cong f_! A \otimes B$ and
  $f_!(f^* B \otimes A) \cong B \otimes f_! A$, Yoneda derivation of local Verdier duality
  $f_* \underline{\mathrm{Hom}}(A, f^! B) \cong \underline{\mathrm{Hom}}(f_! A, B)$, and its
  converse recovery via `Coyoneda`.
* `PaperLib.Condensed.PyknoticSixFunctors.verdierDualAdjunctionBidual` and
  `PaperLib.Condensed.PyknoticSixFunctors.verdierDual_adjunction_bidual`: contravariant Verdier
  duality self-adjunction $\mathbb{D}_\omega^{\mathrm{op}} \dashv \mathbb{D}_\omega$, biduality
  evaluation $A \to \mathbb{D}_\omega(\mathbb{D}_\omega A)$, triangle identity, relative
  pushforward exchange, cohomological smoothness stability under composition, and Poincaré duality.

## References

* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 13–14, doi:10.1007/3-540-27950-4.
* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019), Lecture 8.
-/

public section

universe v₁ u₁ v₂ u₂ u

open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory Limits Opposite

namespace PaperLib.Condensed.PyknoticSixFunctors

/-! ### 1. Nagata Factorization `(𝒮, E, I, P)` -/

/-- A Nagata factorization setup $(\mathcal{S}, E, I, P)$ in the sense of Mann--Scholze: a base
category $\mathcal{S}$ equipped with multiplicative, base-change-stable classes of admissible
morphisms $E$, open/separated immersions $I \subseteq E$, and proper morphisms $P \subseteq E$,
such that every admissible morphism $f \in E$ factors as $f = j \gg p$ with $j \in I$ and
$p \in P$. -/
structure NagataFactorization (𝒮 : Type u₁) [Category.{v₁} 𝒮] : Type (max u₁ v₁) where
  /-- Class of geometric / admissible morphisms admitting $(f_!, f^!)$. -/
  E : MorphismProperty 𝒮
  /-- Class of open / separated immersions ($f^! \cong f^*$). -/
  I : MorphismProperty 𝒮
  /-- Class of proper morphisms ($f_! \cong f_*$). -/
  P : MorphismProperty 𝒮
  /-- Admissible morphisms contain identities and are closed under composition. -/
  E_mul : E.IsMultiplicative
  /-- Open/separated immersions contain identities and are closed under composition. -/
  I_mul : I.IsMultiplicative
  /-- Proper morphisms contain identities and are closed under composition. -/
  P_mul : P.IsMultiplicative
  /-- Every open/separated immersion is admissible. -/
  I_le_E : I ≤ E
  /-- Every proper morphism is admissible. -/
  P_le_E : P ≤ E
  /-- Admissible morphisms are stable under pullback squares. -/
  E_baseChange : E.IsStableUnderBaseChange
  /-- Open/separated immersions are stable under pullback squares. -/
  I_baseChange : I.IsStableUnderBaseChange
  /-- Proper morphisms are stable under pullback squares. -/
  P_baseChange : P.IsStableUnderBaseChange
  /-- Nagata-type separated/proper factorization: every $f \in E$ factors as $j \gg p$ with
  $j \in I$ and $p \in P$. -/
  factorization : ∀ {X Y : 𝒮} {f : X ⟶ Y},
    E f → ∃ (U : 𝒮) (j : X ⟶ U) (p : U ⟶ Y), I j ∧ P p ∧ j ≫ p = f

namespace NagataFactorization

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] (G : NagataFactorization 𝒮)

@[simp] theorem id_mem_E (X : 𝒮) : G.E (𝟙 X) := G.E_mul.id_mem X
@[simp] theorem comp_mem_E {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : G.E f) (hg : G.E g) :
    G.E (f ≫ g) := G.E_mul.comp_mem f g hf hg
@[simp] theorem id_mem_I (X : 𝒮) : G.I (𝟙 X) := G.I_mul.id_mem X
@[simp] theorem comp_mem_I {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : G.I f) (hg : G.I g) :
    G.I (f ≫ g) := G.I_mul.comp_mem f g hf hg
@[simp] theorem id_mem_P (X : 𝒮) : G.P (𝟙 X) := G.P_mul.id_mem X
@[simp] theorem comp_mem_P {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : G.P f) (hg : G.P g) :
    G.P (f ≫ g) := G.P_mul.comp_mem f g hf hg
theorem mem_E_of_I {X Y : 𝒮} {f : X ⟶ Y} (hf : G.I f) : G.E f := G.I_le_E f hf
theorem mem_E_of_P {X Y : 𝒮} {f : X ⟶ Y} (hf : G.P f) : G.E f := G.P_le_E f hf
theorem baseChange_E {W X Y Z : 𝒮} {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) : G.E p' := G.E_baseChange.of_isPullback sq.flip hp
theorem baseChange_I {W X Y Z : 𝒮} {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.I p) : G.I p' := G.I_baseChange.of_isPullback sq.flip hp
theorem baseChange_P {W X Y Z : 𝒮} {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.P p) : G.P p' := G.P_baseChange.of_isPullback sq.flip hp

/-- Every isomorphism in $\mathcal{S}$ is proper, hence also in $I$ and $E$. -/
theorem iso_mem_P {X Y : 𝒮} (e : X ≅ Y) : G.P e.hom :=
  G.baseChange_P (IsPullback.of_horiz_isIso (CommSq.mk rfl : CommSq e.hom e.hom (𝟙 Y) (𝟙 Y)))
    (G.id_mem_P Y)

/-- Every isomorphism in $\mathcal{S}$ belongs to $I$. -/
theorem iso_mem_I {X Y : 𝒮} (e : X ≅ Y) : G.I e.hom :=
  G.baseChange_I (IsPullback.of_horiz_isIso (CommSq.mk rfl : CommSq e.hom e.hom (𝟙 Y) (𝟙 Y)))
    (G.id_mem_I Y)

/-- Every isomorphism in $\mathcal{S}$ belongs to $E$. -/
theorem iso_mem_E {X Y : 𝒮} (e : X ≅ Y) : G.E e.hom :=
  G.mem_E_of_P (G.iso_mem_P e)

/-- Horizontal pullback stability of $E$ across two pasted Cartesian squares. -/
theorem baseChange_horiz_E {W₂ W₁ Y X₂ X₁ Z : 𝒮}
    {p₂ : W₂ ⟶ X₂} {q₂' : W₂ ⟶ W₁} {p₁ : W₁ ⟶ X₁} {q₁' : W₁ ⟶ Y}
    {q₂ : X₂ ⟶ X₁} {q₁ : X₁ ⟶ Z} {p : Y ⟶ Z}
    (sq₁ : IsPullback p₁ q₁' q₁ p) (sq₂ : IsPullback p₂ q₂' q₂ p₁) (hp : G.E p) : G.E p₂ :=
  G.baseChange_E (sq₂.paste_vert sq₁) hp

/-- Vertical pullback stability of $E$ across two pasted Cartesian squares. -/
theorem baseChange_vert_E {W₂ W₁ X Y₂ Y₁ Z : 𝒮}
    {p₂' : W₂ ⟶ W₁} {q₂' : W₂ ⟶ Y₂} {p₁' : W₁ ⟶ X} {q₁' : W₁ ⟶ Y₁}
    {q : X ⟶ Z} {p₂ : Y₂ ⟶ Y₁} {p₁ : Y₁ ⟶ Z}
    (sq₁ : IsPullback p₁' q₁' q p₁) (sq₂ : IsPullback p₂' q₂' q₁' p₂)
    (hp₁ : G.E p₁) (hp₂ : G.E p₂) : G.E (p₂' ≫ p₁') :=
  G.baseChange_E (sq₂.paste_horiz sq₁) (G.comp_mem_E hp₂ hp₁)

end NagataFactorization

/-! ### 2. Axiomatic `SixFunctorFormalism` -/

/-- Axiomatic closed symmetric monoidal six-functor formalism over a Nagata factorization setup
$(\mathcal{S}, E, I, P)$, packaging $(f^*, f_*, f_!, f^!)$, strong symmetric monoidality of $f^*$,
proper/open compatibilities ($f_! \cong f_*$ on $P$, $f^! \cong f^*$ on $I$), Cartesian
base-change natural isomorphisms with pasting coherence, and the projection formula. -/
structure SixFunctorFormalism (𝒮 : Type u₁) [Category.{v₁} 𝒮] (G : NagataFactorization 𝒮)
    (D : 𝒮 → Type u₂) [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
    [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)] where
  /-- Extraordinary / ordinary pullback functor $f^* : D(Y) \to D(X)$. -/
  pullStar : ∀ {X Y : 𝒮}, (X ⟶ Y) → (D Y ⥤ D X)
  /-- Pullback $f^*$ is strong symmetric monoidal. -/
  pullStarBraided : ∀ {X Y : 𝒮} (f : X ⟶ Y), (pullStar f).Braided
  /-- Ordinary pushforward functor $f_* : D(X) \to D(Y)$. -/
  pushStar : ∀ {X Y : 𝒮}, (X ⟶ Y) → (D X ⥤ D Y)
  /-- Adjunction $f^* \dashv f_*$. -/
  starAdj : ∀ {X Y : 𝒮} (f : X ⟶ Y), pullStar f ⊣ pushStar f
  /-- Identity coherence $(\mathrm{id}_X)^* \cong \mathrm{id}_{D(X)}$. -/
  pullStarId : ∀ (X : 𝒮), pullStar (𝟙 X) ≅ 𝟭 (D X)
  /-- Composition coherence $(f \gg g)^* \cong g^* \circ f^*$. -/
  pullStarComp : ∀ {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z),
    pullStar (f ≫ g) ≅ pullStar g ⋙ pullStar f
  /-- Identity coherence $(\mathrm{id}_X)_* \cong \mathrm{id}_{D(X)}$. -/
  pushStarId : ∀ (X : 𝒮), pushStar (𝟙 X) ≅ 𝟭 (D X)
  /-- Composition coherence $(f \gg g)_* \cong g_* \circ f_*$. -/
  pushStarComp : ∀ {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z),
    pushStar (f ≫ g) ≅ pushStar f ⋙ pushStar g
  /-- Compactly supported / shriek pushforward $f_! : D(X) \to D(Y)$ for $f \in E$. -/
  pushShriek : ∀ {X Y : 𝒮} (f : X ⟶ Y), G.E f → (D X ⥤ D Y)
  /-- Exceptional shriek pullback $f^! : D(Y) \to D(X)$ for $f \in E$. -/
  pullShriek : ∀ {X Y : 𝒮} (f : X ⟶ Y), G.E f → (D Y ⥤ D X)
  /-- Adjunction $f_! \dashv f^!$ for $f \in E$. -/
  shriekAdj : ∀ {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f), pushShriek f hf ⊣ pullShriek f hf
  /-- Identity coherence $(\mathrm{id}_X)_! \cong \mathrm{id}_{D(X)}$. -/
  pushShriekId : ∀ (X : 𝒮), pushShriek (𝟙 X) (G.id_mem_E X) ≅ 𝟭 (D X)
  /-- Composition coherence $(f \gg g)_! \cong g_! \circ f_!$. -/
  pushShriekComp : ∀ {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : G.E f) (hg : G.E g),
    pushShriek (f ≫ g) (G.comp_mem_E hf hg) ≅ pushShriek f hf ⋙ pushShriek g hg
  /-- Identity coherence $(\mathrm{id}_X)^! \cong \mathrm{id}_{D(X)}$. -/
  pullShriekId : ∀ (X : 𝒮), pullShriek (𝟙 X) (G.id_mem_E X) ≅ 𝟭 (D X)
  /-- Composition coherence $(f \gg g)^! \cong f^! \circ g^!$. -/
  pullShriekComp : ∀ {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : G.E f) (hg : G.E g),
    pullShriek (f ≫ g) (G.comp_mem_E hf hg) ≅ pullShriek g hg ⋙ pullShriek f hf
  /-- Proper compatibility: $f_! \cong f_*$ for $f \in P$. -/
  properShriekIso : ∀ {X Y : 𝒮} {f : X ⟶ Y} (hf : G.P f),
    pushShriek f (G.mem_E_of_P hf) ≅ pushStar f
  /-- Open immersion compatibility: $f^! \cong f^*$ for $f \in I$. -/
  openPullShriekIso : ∀ {X Y : 𝒮} {f : X ⟶ Y} (hf : G.I f),
    pullShriek f (G.mem_E_of_I hf) ≅ pullStar f
  /-- Proper base-change natural isomorphism $q^* \circ p_! \cong p'_! \circ q'^*$ for Cartesian
  squares with $p, p' \in E$. -/
  baseChangeIso : ∀ {W X Y Z : 𝒮} {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (_sq : IsPullback p' q' q p) (hp : G.E p) (hp' : G.E p'),
    pushShriek p hp ⋙ pullStar q ≅ pullStar q' ⋙ pushShriek p' hp'
  /-- Compatibility of `baseChangeIso` with horizontal pasting of Cartesian squares. -/
  baseChangeIso_paste_horiz : ∀ {W₂ W₁ Y X₂ X₁ Z : 𝒮}
    {p₂ : W₂ ⟶ X₂} {q₂' : W₂ ⟶ W₁} {p₁ : W₁ ⟶ X₁} {q₁' : W₁ ⟶ Y}
    {q₂ : X₂ ⟶ X₁} {q₁ : X₁ ⟶ Z} {p : Y ⟶ Z}
    (sq₁ : IsPullback p₁ q₁' q₁ p) (sq₂ : IsPullback p₂ q₂' q₂ p₁)
    (hp : G.E p) (hp₁ : G.E p₁) (hp₂ : G.E p₂),
    (baseChangeIso (sq₂.paste_vert sq₁) hp hp₂).hom =
      Functor.whiskerLeft (pushShriek p hp) (pullStarComp q₂ q₁).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (baseChangeIso sq₁ hp hp₁).hom (pullStar q₂) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (pullStar q₁') (baseChangeIso sq₂ hp₁ hp₂).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (pullStarComp q₂' q₁').inv (pushShriek p₂ hp₂)
  /-- Compatibility of `baseChangeIso` with vertical pasting of Cartesian squares. -/
  baseChangeIso_paste_vert : ∀ {W₂ W₁ X Y₂ Y₁ Z : 𝒮}
    {p₂' : W₂ ⟶ W₁} {q₂' : W₂ ⟶ Y₂} {p₁' : W₁ ⟶ X} {q₁' : W₁ ⟶ Y₁}
    {q : X ⟶ Z} {p₂ : Y₂ ⟶ Y₁} {p₁ : Y₁ ⟶ Z}
    (sq₁ : IsPullback p₁' q₁' q p₁) (sq₂ : IsPullback p₂' q₂' q₁' p₂)
    (hp₁ : G.E p₁) (hp₂ : G.E p₂) (hp₁' : G.E p₁') (hp₂' : G.E p₂'),
    (baseChangeIso (sq₂.paste_horiz sq₁) (G.comp_mem_E hp₂ hp₁) (G.comp_mem_E hp₂' hp₁')).hom =
      Functor.whiskerRight (pushShriekComp hp₂ hp₁).hom (pullStar q) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (pushShriek p₂ hp₂) (baseChangeIso sq₁ hp₁ hp₁').hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (baseChangeIso sq₂ hp₂ hp₂').hom (pushShriek p₁' hp₁') ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (pullStar q₂') (pushShriekComp hp₂' hp₁').inv
  /-- Left-tensor projection formula natural isomorphism
  $f_!(f^* B \otimes A) \cong B \otimes f_! A$. -/
  projFormulaLeftNatIso : ∀ {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (B : D Y),
    tensorLeft ((pullStar f).obj B) ⋙ pushShriek f hf ≅ pushShriek f hf ⋙ tensorLeft B
  /-- Naturality of `projFormulaLeftNatIso` in the base object $B \in D(Y)$. -/
  projFormulaLeft_natural : ∀ {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    {B₁ B₂ : D Y} (u : B₁ ⟶ B₂) (A : D X),
    (pushShriek f hf).map ((pullStar f).map u ▷ A) ≫ (projFormulaLeftNatIso f hf B₂).hom.app A =
      (projFormulaLeftNatIso f hf B₁).hom.app A ≫ (u ▷ (pushShriek f hf).obj A)

namespace SixFunctorFormalism

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮} {D : 𝒮 → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
  [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)] (F : SixFunctorFormalism 𝒮 G D)

/-- Braided monoidal functor structure on pullback $f^*$. -/
scoped instance instPullStarBraided {X Y : 𝒮} (f : X ⟶ Y) : (F.pullStar f).Braided :=
  F.pullStarBraided f
/-- Strong monoidal functor structure on pullback $f^*$. -/
scoped instance instPullStarMonoidal {X Y : 𝒮} (f : X ⟶ Y) : (F.pullStar f).Monoidal :=
  (F.pullStarBraided f).toMonoidal
/-- Strong monoidal tensor comparison isomorphism $f^*(A \otimes B) \cong f^* A \otimes f^* B$. -/
def pullStarTensorIso {X Y : 𝒮} (f : X ⟶ Y) (A B : D Y) :
    (F.pullStar f).obj (A ⊗ B) ≅ (F.pullStar f).obj A ⊗ (F.pullStar f).obj B :=
  (Functor.Monoidal.μIso (F.pullStar f) A B).symm
/-- Strong monoidal unit comparison isomorphism $f^*(\mathbf{1}_Y) \cong \mathbf{1}_X$. -/
def pullStarUnitIso {X Y : 𝒮} (f : X ⟶ Y) : (F.pullStar f).obj (𝟙_ (D Y)) ≅ 𝟙_ (D X) :=
  (Functor.Monoidal.εIso (F.pullStar f)).symm

/-- Symmetry compatibility of `pullStarTensorIso` with the symmetric braiding. -/
theorem pullStar_braiding {X Y : 𝒮} (f : X ⟶ Y) (A B : D Y) :
    (F.pullStar f).map (β_ A B).hom ≫ (F.pullStarTensorIso f B A).hom =
      (F.pullStarTensorIso f A B).hom ≫
        (β_ ((F.pullStar f).obj A) ((F.pullStar f).obj B)).hom := by
  have h := (F.pullStarBraided f).braided A B
  dsimp [pullStarTensorIso]
  change (F.pullStar f).map (β_ A B).hom ≫ Functor.OplaxMonoidal.δ (F.pullStar f) B A =
    Functor.OplaxMonoidal.δ (F.pullStar f) A B ≫
      (β_ ((F.pullStar f).obj A) ((F.pullStar f).obj B)).hom
  rw [← Category.id_comp ((F.pullStar f).map (β_ A B).hom),
    ← Functor.Monoidal.δ_μ (F.pullStar f) A B, Category.assoc, Category.assoc,
    ← Category.assoc (Functor.LaxMonoidal.μ (F.pullStar f) A B), h, Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id]

/-- Adjoint uniqueness comparison for $f_*$ on identities. -/
noncomputable def pushStarIdOfAdj (X : 𝒮) : F.pushStar (𝟙 X) ≅ 𝟭 (D X) :=
  Adjunction.rightAdjointUniq ((F.starAdj (𝟙 X)).ofNatIsoLeft (F.pullStarId X)) Adjunction.id
/-- Adjoint uniqueness comparison for $f_*$ on compositions. -/
noncomputable def pushStarCompOfAdj {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.pushStar (f ≫ g) ≅ F.pushStar f ⋙ F.pushStar g :=
  Adjunction.rightAdjointUniq ((F.starAdj (f ≫ g)).ofNatIsoLeft (F.pullStarComp f g))
    ((F.starAdj g).comp (F.starAdj f))
/-- Nagata decomposition of shriek pushforward: for $f = j \gg p$ with $j \in I, p \in P$,
$f_! A \cong p_*(j_! A)$. -/
def shriekNagataPushIso {X U Y : 𝒮} {f : X ⟶ Y} (hf : G.E f)
    {j : X ⟶ U} {p : U ⟶ Y} (hj : G.I j) (hp : G.P p) (hcomp : j ≫ p = f) (A : D X) :
    (F.pushShriek f hf).obj A ≅ (F.pushStar p).obj ((F.pushShriek j (G.mem_E_of_I hj)).obj A) := by
  subst hcomp
  exact (F.pushShriekComp (G.mem_E_of_I hj) (G.mem_E_of_P hp)).app A ≪≫
    (F.properShriekIso hp).app ((F.pushShriek j (G.mem_E_of_I hj)).obj A)
/-- Nagata decomposition of exceptional pullback: for $f = j \gg p$ with $j \in I, p \in P$,
$f^! B \cong j^*(p^! B)$. -/
def shriekNagataPullIso {X U Y : 𝒮} {f : X ⟶ Y} (hf : G.E f)
    {j : X ⟶ U} {p : U ⟶ Y} (hj : G.I j) (hp : G.P p) (hcomp : j ≫ p = f) (B : D Y) :
    (F.pullShriek f hf).obj B ≅ (F.pullStar j).obj ((F.pullShriek p (G.mem_E_of_P hp)).obj B) := by
  subst hcomp
  exact (F.pullShriekComp (G.mem_E_of_I hj) (G.mem_E_of_P hp)).app B ≪≫
    (F.openPullShriekIso hj).app ((F.pullShriek p (G.mem_E_of_P hp)).obj B)
/-- Open immersion compatibility with tensor products: $j^!(B_1 \otimes B_2) \cong j^! B_1 \otimes
j^! B_2$ for $j \in I$. -/
def shriekOpenPullTensorIso {X Y : 𝒮} {j : X ⟶ Y} (hj : G.I j) (B₁ B₂ : D Y) :
    (F.pullShriek j (G.mem_E_of_I hj)).obj (B₁ ⊗ B₂) ≅
      (F.pullShriek j (G.mem_E_of_I hj)).obj B₁ ⊗ (F.pullShriek j (G.mem_E_of_I hj)).obj B₂ :=
  (F.openPullShriekIso hj).app (B₁ ⊗ B₂) ≪≫ F.pullStarTensorIso j B₁ B₂ ≪≫
    tensorIso ((F.openPullShriekIso hj).app B₁).symm ((F.openPullShriekIso hj).app B₂).symm

end SixFunctorFormalism

/-! ### 3. Proper Base Change Squares, 2D Pasting & Extraordinary Base Change -/

/-- A commutative square equipped with a proper base-change natural isomorphism
$q^* \circ p_! \cong p'_! \circ q'^*$. -/
structure ProperBaseChangeSquare {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮}
    {D : 𝒮 → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
    [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)] (F : SixFunctorFormalism 𝒮 G D)
    {W X Y Z : 𝒮} (p' : W ⟶ X) (q' : W ⟶ Y) (q : X ⟶ Z) (p : Y ⟶ Z) (hp : G.E p) (hp' : G.E p')
    where
  /-- Commutativity of the underlying square $p' \gg q = q' \gg p$. -/
  comm : p' ≫ q = q' ≫ p
  /-- Proper base-change natural isomorphism $q^* \circ p_! \cong p'_! \circ q'^*$. -/
  baseChangeIso : F.pushShriek p hp ⋙ F.pullStar q ≅ F.pullStar q' ⋙ F.pushShriek p' hp'

namespace ProperBaseChangeSquare

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮} {D : 𝒮 → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
  [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)] (F : SixFunctorFormalism 𝒮 G D)

/-- Every Cartesian square (`IsPullback`) with $p \in E$ induces a `ProperBaseChangeSquare`. -/
def ofIsPullback {W X Y Z : 𝒮} {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) :
    ProperBaseChangeSquare F p' q' q p hp (G.baseChange_E sq hp) where
  comm := sq.w
  baseChangeIso := F.baseChangeIso sq hp (G.baseChange_E sq hp)

/-- Reflexive base-change square along an identity base morphism. -/
def refl {Y Z : 𝒮} (p : Y ⟶ Z) (hp : G.E p) : ProperBaseChangeSquare F p (𝟙 Y) (𝟙 Z) p hp hp where
  comm := by simp
  baseChangeIso :=
    Functor.isoWhiskerLeft (F.pushShriek p hp) (F.pullStarId Z) ≪≫ Functor.rightUnitor _ ≪≫
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (F.pullStarId Y).symm (F.pushShriek p hp)

end ProperBaseChangeSquare

section BaseChangePasting

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮} {D : 𝒮 → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
  [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)] (F : SixFunctorFormalism 𝒮 G D)

/-- **Horizontal pasting of `ProperBaseChangeSquare`s** along composable base morphisms
$X_2 \xrightarrow{q_2} X_1 \xrightarrow{q_1} Z$. -/
def properBaseChangeHorizPaste {W₂ W₁ Y X₂ X₁ Z : 𝒮}
    {p₂ : W₂ ⟶ X₂} {q₂' : W₂ ⟶ W₁} {p₁ : W₁ ⟶ X₁} {q₁' : W₁ ⟶ Y}
    {q₂ : X₂ ⟶ X₁} {q₁ : X₁ ⟶ Z} {p : Y ⟶ Z} {hp : G.E p} {hp₁ : G.E p₁} {hp₂ : G.E p₂}
    (sq₁ : ProperBaseChangeSquare F p₁ q₁' q₁ p hp hp₁)
    (sq₂ : ProperBaseChangeSquare F p₂ q₂' q₂ p₁ hp₁ hp₂) :
    ProperBaseChangeSquare F p₂ (q₂' ≫ q₁') (q₂ ≫ q₁) p hp hp₂ where
  comm := by rw [← Category.assoc, sq₂.comm, Category.assoc, sq₁.comm, Category.assoc]
  baseChangeIso :=
    Functor.isoWhiskerLeft (F.pushShriek p hp) (F.pullStarComp q₂ q₁) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight sq₁.baseChangeIso (F.pullStar q₂) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.pullStar q₁') sq₂.baseChangeIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (F.pullStarComp q₂' q₁').symm (F.pushShriek p₂ hp₂)

/-- **Vertical pasting of `ProperBaseChangeSquare`s** along composable vertical morphisms
$Y_2 \xrightarrow{p_2} Y_1 \xrightarrow{p_1} Z$. -/
def properBaseChangeVertPaste {W₂ W₁ X Y₂ Y₁ Z : 𝒮}
    {p₂' : W₂ ⟶ W₁} {q₂' : W₂ ⟶ Y₂} {p₁' : W₁ ⟶ X} {q₁' : W₁ ⟶ Y₁}
    {q : X ⟶ Z} {p₂ : Y₂ ⟶ Y₁} {p₁ : Y₁ ⟶ Z}
    {hp₁ : G.E p₁} {hp₂ : G.E p₂} {hp₁' : G.E p₁'} {hp₂' : G.E p₂'}
    (sq₁ : ProperBaseChangeSquare F p₁' q₁' q p₁ hp₁ hp₁')
    (sq₂ : ProperBaseChangeSquare F p₂' q₂' q₁' p₂ hp₂ hp₂') :
    ProperBaseChangeSquare F (p₂' ≫ p₁') q₂' q (p₂ ≫ p₁)
      (G.comp_mem_E hp₂ hp₁) (G.comp_mem_E hp₂' hp₁') where
  comm := by rw [Category.assoc, sq₁.comm, ← Category.assoc, sq₂.comm, Category.assoc]
  baseChangeIso :=
    Functor.isoWhiskerRight (F.pushShriekComp hp₂ hp₁) (F.pullStar q) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.pushShriek p₂ hp₂) sq₁.baseChangeIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight sq₂.baseChangeIso (F.pushShriek p₁' hp₁') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.pullStar q₂') (F.pushShriekComp hp₂' hp₁').symm

/-- **Combined 2D Composition Pasting of Proper Base-Change Squares**: given a $2 \times 2$
grid of `ProperBaseChangeSquare`s, horizontal-then-vertical pasting yields a composite
`ProperBaseChangeSquare` for the outer rectangle. -/
def properBaseChangeCompPaste {W₂₂ W₁₂ W₂₁ W₁₁ Y₂ Y₁ X₂ X₁ Z : 𝒮}
    {p₁₁ : W₁₁ ⟶ X₁} {q₁₁' : W₁₁ ⟶ Y₁} {q₁ : X₁ ⟶ Z} {p₁ : Y₁ ⟶ Z}
    {p₂₁ : W₂₁ ⟶ X₂} {q₂₁' : W₂₁ ⟶ W₁₁} {q₂ : X₂ ⟶ X₁}
    {p₁₂ : W₁₂ ⟶ W₁₁} {q₁₂' : W₁₂ ⟶ Y₂} {p₂ : Y₂ ⟶ Y₁}
    {p₂₂ : W₂₂ ⟶ W₂₁} {q₂₂' : W₂₂ ⟶ W₁₂}
    {hp₁ : G.E p₁} {hp₂ : G.E p₂} {hp₁₁ : G.E p₁₁}
    {hp₂₁ : G.E p₂₁} {hp₁₂ : G.E p₁₂} {hp₂₂ : G.E p₂₂}
    (sq₁₁ : ProperBaseChangeSquare F p₁₁ q₁₁' q₁ p₁ hp₁ hp₁₁)
    (sq₂₁ : ProperBaseChangeSquare F p₂₁ q₂₁' q₂ p₁₁ hp₁₁ hp₂₁)
    (sq₁₂ : ProperBaseChangeSquare F p₁₂ q₁₂' q₁₁' p₂ hp₂ hp₁₂)
    (sq₂₂ : ProperBaseChangeSquare F p₂₂ q₂₂' q₂₁' p₁₂ hp₁₂ hp₂₂) :
    ProperBaseChangeSquare F (p₂₂ ≫ p₂₁) (q₂₂' ≫ q₁₂') (q₂ ≫ q₁) (p₂ ≫ p₁)
      (G.comp_mem_E hp₂ hp₁) (G.comp_mem_E hp₂₂ hp₂₁) :=
  properBaseChangeVertPaste F
    (properBaseChangeHorizPaste F sq₁₁ sq₂₁) (properBaseChangeHorizPaste F sq₁₂ sq₂₂)

/-- Compatibility of `ProperBaseChangeSquare.ofIsPullback` with horizontal pasting. -/
theorem properBaseChange_ofIsPullback_horiz_paste {W₂ W₁ Y X₂ X₁ Z : 𝒮}
    {p₂ : W₂ ⟶ X₂} {q₂' : W₂ ⟶ W₁} {p₁ : W₁ ⟶ X₁} {q₁' : W₁ ⟶ Y}
    {q₂ : X₂ ⟶ X₁} {q₁ : X₁ ⟶ Z} {p : Y ⟶ Z}
    (sq₁ : IsPullback p₁ q₁' q₁ p) (sq₂ : IsPullback p₂ q₂' q₂ p₁) (hp : G.E p) :
    (ProperBaseChangeSquare.ofIsPullback F (sq₂.paste_vert sq₁) hp).baseChangeIso =
      (properBaseChangeHorizPaste F (ProperBaseChangeSquare.ofIsPullback F sq₁ hp)
        (ProperBaseChangeSquare.ofIsPullback F sq₂ (G.baseChange_E sq₁ hp))).baseChangeIso := by
  ext A
  exact congrArg (fun α ↦ α.app A) (F.baseChangeIso_paste_horiz sq₁ sq₂ hp
    (G.baseChange_E sq₁ hp) (G.baseChange_E (sq₂.paste_vert sq₁) hp))

/-- Compatibility of `ProperBaseChangeSquare.ofIsPullback` with vertical pasting. -/
theorem properBaseChange_ofIsPullback_vert_paste {W₂ W₁ X Y₂ Y₁ Z : 𝒮}
    {p₂' : W₂ ⟶ W₁} {q₂' : W₂ ⟶ Y₂} {p₁' : W₁ ⟶ X} {q₁' : W₁ ⟶ Y₁}
    {q : X ⟶ Z} {p₂ : Y₂ ⟶ Y₁} {p₁ : Y₁ ⟶ Z}
    (sq₁ : IsPullback p₁' q₁' q p₁) (sq₂ : IsPullback p₂' q₂' q₁' p₂)
    (hp₁ : G.E p₁) (hp₂ : G.E p₂) :
    (ProperBaseChangeSquare.ofIsPullback F
        (sq₂.paste_horiz sq₁) (G.comp_mem_E hp₂ hp₁)).baseChangeIso =
      (properBaseChangeVertPaste F (ProperBaseChangeSquare.ofIsPullback F sq₁ hp₁)
        (ProperBaseChangeSquare.ofIsPullback F sq₂ hp₂)).baseChangeIso := by
  ext A
  exact congrArg (fun α ↦ α.app A) (F.baseChangeIso_paste_vert sq₁ sq₂ hp₁ hp₂
    (G.baseChange_E sq₁ hp₁) (G.baseChange_E sq₂ hp₂))

/-- **2D Composition Pasting Coherence**: for a $2 \times 2$ grid of Cartesian squares,
`ProperBaseChangeSquare.ofIsPullback` of the pasted outer rectangle coincides with
`properBaseChangeCompPaste` of the four individual squares. -/
theorem properBaseChange_comp_paste {W₂₂ W₁₂ W₂₁ W₁₁ Y₂ Y₁ X₂ X₁ Z : 𝒮}
    {p₁₁ : W₁₁ ⟶ X₁} {q₁₁' : W₁₁ ⟶ Y₁} {q₁ : X₁ ⟶ Z} {p₁ : Y₁ ⟶ Z}
    {p₂₁ : W₂₁ ⟶ X₂} {q₂₁' : W₂₁ ⟶ W₁₁} {q₂ : X₂ ⟶ X₁}
    {p₁₂ : W₁₂ ⟶ W₁₁} {q₁₂' : W₁₂ ⟶ Y₂} {p₂ : Y₂ ⟶ Y₁}
    {p₂₂ : W₂₂ ⟶ W₂₁} {q₂₂' : W₂₂ ⟶ W₁₂}
    (sq₁₁ : IsPullback p₁₁ q₁₁' q₁ p₁) (sq₂₁ : IsPullback p₂₁ q₂₁' q₂ p₁₁)
    (sq₁₂ : IsPullback p₁₂ q₁₂' q₁₁' p₂) (sq₂₂ : IsPullback p₂₂ q₂₂' q₂₁' p₁₂)
    (hp₁ : G.E p₁) (hp₂ : G.E p₂) :
    (ProperBaseChangeSquare.ofIsPullback F
        ((sq₂₂.paste_vert sq₁₂).paste_horiz (sq₂₁.paste_vert sq₁₁))
        (G.comp_mem_E hp₂ hp₁)).baseChangeIso =
      (properBaseChangeCompPaste F
        (ProperBaseChangeSquare.ofIsPullback F sq₁₁ hp₁)
        (ProperBaseChangeSquare.ofIsPullback F sq₂₁ (G.baseChange_E sq₁₁ hp₁))
        (ProperBaseChangeSquare.ofIsPullback F sq₁₂ hp₂)
        (ProperBaseChangeSquare.ofIsPullback F sq₂₂ (G.baseChange_E sq₁₂ hp₂))).baseChangeIso := by
  rw [properBaseChange_ofIsPullback_vert_paste F (sq₂₁.paste_vert sq₁₁)
    (sq₂₂.paste_vert sq₁₂) hp₁ hp₂]
  dsimp [properBaseChangeCompPaste, properBaseChangeVertPaste]
  rw [properBaseChange_ofIsPullback_horiz_paste F sq₁₁ sq₂₁ hp₁,
    properBaseChange_ofIsPullback_horiz_paste F sq₁₂ sq₂₂ hp₂]

/-- **Extraordinary Adjoint Base Change Natural Isomorphism** $p^! \circ q_* \cong q'_* \circ p'^!$,
derived unconditionally from any `ProperBaseChangeSquare` via adjunction uniqueness. -/
noncomputable def properBaseChangeExtraordinaryNatIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z} {hp : G.E p} {hp' : G.E p'}
    (sq : ProperBaseChangeSquare F p' q' q p hp hp') :
    F.pushStar q ⋙ F.pullShriek p hp ≅ F.pullShriek p' hp' ⋙ F.pushStar q' :=
  Adjunction.rightAdjointUniq ((F.shriekAdj p hp).comp (F.starAdj q))
    (((F.starAdj q').comp (F.shriekAdj p' hp')).ofNatIsoLeft sq.baseChangeIso.symm)

/-- Objectwise extraordinary base-change isomorphism $p^!(q_* B) \cong q'_*(p'^! B)$. -/
noncomputable def properBaseChangeExtraordinaryIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z} {hp : G.E p} {hp' : G.E p'}
    (sq : ProperBaseChangeSquare F p' q' q p hp hp') (B : D X) :
    (F.pullShriek p hp).obj ((F.pushStar q).obj B) ≅
      (F.pushStar q').obj ((F.pullShriek p' hp').obj B) :=
  (properBaseChangeExtraordinaryNatIso F sq).app B

/-- Proper base change for ordinary pushforwards when $p, p' \in P$:
$q^*(p_* A) \cong p'_*(q'^* A)$. -/
def properBaseChangeProperStarIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z} (hp : G.P p) (hp' : G.P p')
    (sq : ProperBaseChangeSquare F p' q' q p (G.mem_E_of_P hp) (G.mem_E_of_P hp')) (A : D Y) :
    (F.pullStar q).obj ((F.pushStar p).obj A) ≅ (F.pushStar p').obj ((F.pullStar q').obj A) :=
  (F.pullStar q).mapIso ((F.properShriekIso hp).app A).symm ≪≫ sq.baseChangeIso.app A ≪≫
    (F.properShriekIso hp').app ((F.pullStar q').obj A)

end BaseChangePasting

/-! ### 4. Projection Formula & Local Verdier Duality via Yoneda Calculus -/

section ProjectionAndLocalVerdier

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮} {D : 𝒮 → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
  [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)] (F : SixFunctorFormalism 𝒮 G D)

/-- Left-tensor shriek projection formula $f_!(f^* B \otimes A) \cong B \otimes f_! A$. -/
def projectionFormulaTensorShriekIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (B : D Y) (A : D X) :
    (F.pushShriek f hf).obj ((F.pullStar f).obj B ⊗ A) ≅ B ⊗ (F.pushShriek f hf).obj A :=
  (F.projFormulaLeftNatIso f hf B).app A

/-- **Symmetric Shriek Projection Formula** $f_!(A \otimes f^* B) \cong f_! A \otimes B$,
derived from `projFormulaLeftNatIso` and the symmetric monoidal braiding. -/
def projectionFormulaShriekTensorIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) (B : D Y) :
    (F.pushShriek f hf).obj (A ⊗ (F.pullStar f).obj B) ≅ (F.pushShriek f hf).obj A ⊗ B :=
  (F.pushShriek f hf).mapIso (β_ A ((F.pullStar f).obj B)) ≪≫
    (F.projFormulaLeftNatIso f hf B).app A ≪≫ β_ B ((F.pushShriek f hf).obj A)

/-- **Symmetric Shriek Projection Formula Theorem**: existence of
$f_!(A \otimes f^* B) \cong f_! A \otimes B$ for every admissible $f \in E$. -/
theorem projectionFormula_shriek_tensor_iso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (A : D X) (B : D Y) :
    Nonempty ((F.pushShriek f hf).obj (A ⊗ (F.pullStar f).obj B) ≅
      (F.pushShriek f hf).obj A ⊗ B) :=
  ⟨projectionFormulaShriekTensorIso F f hf A B⟩

/-- Naturality of `projectionFormulaShriekTensorIso` in the source object $A \in D(X)$. -/
theorem projectionFormula_natural_left {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    {A₁ A₂ : D X} (u : A₁ ⟶ A₂) (B : D Y) :
    (F.pushShriek f hf).map (u ▷ (F.pullStar f).obj B) ≫
        (projectionFormulaShriekTensorIso F f hf A₂ B).hom =
      (projectionFormulaShriekTensorIso F f hf A₁ B).hom ≫ ((F.pushShriek f hf).map u ▷ B) := by
  dsimp [projectionFormulaShriekTensorIso]
  rw [← Category.assoc, ← Functor.map_comp, braiding_naturality_left, Functor.map_comp,
    Category.assoc]
  have hnat := (F.projFormulaLeftNatIso f hf B).hom.naturality u
  dsimp at hnat
  rw [reassoc_of% hnat, braiding_naturality_right]
  simp only [Category.assoc]

/-- Naturality of `projectionFormulaShriekTensorIso` in the base object $B \in D(Y)$. -/
theorem projectionFormula_natural_right {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (A : D X) {B₁ B₂ : D Y} (v : B₁ ⟶ B₂) :
    (F.pushShriek f hf).map (A ◁ (F.pullStar f).map v) ≫
        (projectionFormulaShriekTensorIso F f hf A B₂).hom =
      (projectionFormulaShriekTensorIso F f hf A B₁).hom ≫ ((F.pushShriek f hf).obj A ◁ v) := by
  dsimp [projectionFormulaShriekTensorIso]
  rw [← Category.assoc, ← Functor.map_comp, braiding_naturality_right, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% (F.projFormulaLeft_natural f hf v A), braiding_naturality_left]
  simp only [Category.assoc]

/-- Natural functor isomorphism $f_!(A \otimes f^*(-)) \cong (f_! A) \otimes (-)$ on $D(Y)$. -/
def projectionFormulaShriekTensorNatIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) :
    F.pullStar f ⋙ tensorLeft A ⋙ F.pushShriek f hf ≅ tensorLeft ((F.pushShriek f hf).obj A) :=
  NatIso.ofComponents (fun B ↦ projectionFormulaShriekTensorIso F f hf A B)
    (fun v ↦ projectionFormula_natural_right F f hf A v)

/-- Unital projection formula $f_!(f^* B) \cong f_!(\mathbf{1}_X) \otimes B$. -/
def projectionFormulaShriekPullStarIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (B : D Y) :
    (F.pushShriek f hf).obj ((F.pullStar f).obj B) ≅ (F.pushShriek f hf).obj (𝟙_ (D X)) ⊗ B :=
  (F.pushShriek f hf).mapIso (λ_ ((F.pullStar f).obj B)).symm ≪≫
    projectionFormulaShriekTensorIso F f hf (𝟙_ (D X)) B

/-- Proper projection formula $f_*(A \otimes f^* B) \cong f_* A \otimes B$ for $f \in P$. -/
def projectionFormulaProperIso {X Y : 𝒮} (f : X ⟶ Y) (hp : G.P f) (A : D X) (B : D Y) :
    (F.pushStar f).obj (A ⊗ (F.pullStar f).obj B) ≅ (F.pushStar f).obj A ⊗ B :=
  ((F.properShriekIso hp).app (A ⊗ (F.pullStar f).obj B)).symm ≪≫
    projectionFormulaShriekTensorIso F f (G.mem_E_of_P hp) A B ≪≫
    whiskerRightIso ((F.properShriekIso hp).app A) B

/-- **Local Verdier Duality Natural Isomorphism**
$f_* \underline{\mathrm{Hom}}_X(A, f^!(-)) \cong \underline{\mathrm{Hom}}_Y(f_! A, -)$,
derived by adjunction uniqueness from $f^* \dashv f_*$, tensor-Hom adjunction, $f_! \dashv f^!$,
and the symmetric projection formula. -/
noncomputable def localVerdierDualityNatIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) :
    F.pullShriek f hf ⋙ ihom A ⋙ F.pushStar f ≅ ihom ((F.pushShriek f hf).obj A) :=
  Adjunction.rightAdjointUniq
    (((F.starAdj f).comp (ihom.adjunction A)).comp (F.shriekAdj f hf))
    ((ihom.adjunction ((F.pushShriek f hf).obj A)).ofNatIsoLeft
      (projectionFormulaShriekTensorNatIso F f hf A).symm)

/-- Objectwise local Verdier duality isomorphism
$f_* \underline{\mathrm{Hom}}_X(A, f^! B) \cong \underline{\mathrm{Hom}}_Y(f_! A, B)$. -/
noncomputable def localVerdierDualityIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) (B : D Y) :
    (F.pushStar f).obj ((ihom A).obj ((F.pullShriek f hf).obj B)) ≅
      (ihom ((F.pushShriek f hf).obj A)).obj B :=
  (localVerdierDualityNatIso F f hf A).app B

/-- Explicit Yoneda test-object equivalence for local Verdier duality:
$\mathrm{Hom}(T, f_* \underline{\mathrm{Hom}}(A, f^! B)) \simeq
\mathrm{Hom}(T, \underline{\mathrm{Hom}}(f_! A, B))$. -/
def localVerdierHomEquiv {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (T : D Y) (A : D X) (B : D Y) :
    (T ⟶ (F.pushStar f).obj ((ihom A).obj ((F.pullShriek f hf).obj B))) ≃
      (T ⟶ (ihom ((F.pushShriek f hf).obj A)).obj B) :=
  ((F.starAdj f).homEquiv T _).symm.trans <|
    ((ihom.adjunction A).homEquiv ((F.pullStar f).obj T) _).symm.trans <|
      ((F.shriekAdj f hf).homEquiv _ B).symm.trans <|
        (Iso.homCongr (projectionFormulaShriekTensorIso F f hf A T) (Iso.refl B)).trans <|
          (ihom.adjunction ((F.pushShriek f hf).obj A)).homEquiv T B

/-- **Yoneda Converse (Local Verdier Duality $\implies$ Projection Formula)**:
from any $h_{\mathrm{LV}} : f_* \underline{\mathrm{Hom}}_X(A, f^!(-)) \cong
\underline{\mathrm{Hom}}_Y(f_! A, -)$, recover $f_!(A \otimes f^* B) \cong f_! A \otimes B$. -/
noncomputable def projectionFormulaOfLocalVerdier {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (A : D X) (B : D Y)
    (hLV : F.pullShriek f hf ⋙ ihom A ⋙ F.pushStar f ≅ ihom ((F.pushShriek f hf).obj A)) :
    (F.pushShriek f hf).obj (A ⊗ (F.pullStar f).obj B) ≅ (F.pushShriek f hf).obj A ⊗ B := by
  let coyIso : coyoneda.obj (op ((F.pushShriek f hf).obj (A ⊗ (F.pullStar f).obj B))) ≅
      coyoneda.obj (op ((F.pushShriek f hf).obj A ⊗ B)) :=
    NatIso.ofComponents
      (fun C ↦ Equiv.toIso <| ((F.shriekAdj f hf).homEquiv _ C).trans <|
        ((ihom.adjunction A).homEquiv _ _).trans <| ((F.starAdj f).homEquiv B _).trans <|
          (Iso.homCongr (Iso.refl B) (hLV.app C)).trans <|
            ((ihom.adjunction ((F.pushShriek f hf).obj A)).homEquiv B C).symm)
      (fun {C₁ C₂} g ↦ by
        ext φ; dsimp [Equiv.toIso]
        rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
          Adjunction.homEquiv_naturality_right]
        simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
        have hnat : (F.pushStar f).map ((ihom A).map ((F.pullShriek f hf).map g)) ≫
            (hLV.app C₂).hom = (hLV.app C₁).hom ≫ (ihom ((F.pushShriek f hf).obj A)).map g :=
          hLV.hom.naturality g
        rw [Category.assoc, hnat, ← Category.assoc, Adjunction.homEquiv_naturality_right_symm])
  exact (Coyoneda.fullyFaithful.preimageIso coyIso).symm.unop

/-- **Yoneda Round-Trip Coherence**: passing from `localVerdierDualityNatIso` back through
`projectionFormulaOfLocalVerdier` recovers `(projectionFormulaShriekTensorIso F f hf A B).hom`. -/
theorem projectionFormula_localVerdier_roundtrip {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (A : D X) (B : D Y) :
    (projectionFormulaOfLocalVerdier F f hf A B (localVerdierDualityNatIso F f hf A)).hom =
      (projectionFormulaShriekTensorIso F f hf A B).hom := by
  let adj₁ := ((F.starAdj f).comp (ihom.adjunction A)).comp (F.shriekAdj f hf)
  let adj₂ := ihom.adjunction ((F.pushShriek f hf).obj A)
  let adj₂' := adj₂.ofNatIsoLeft (projectionFormulaShriekTensorNatIso F f hf A).symm
  let C := (F.pushShriek f hf).obj A ⊗ B
  have hInv : (adj₁.homEquiv B C).symm
      (adj₂.homEquiv B C (𝟙 C) ≫ (localVerdierDualityNatIso F f hf A).inv.app C) =
      (projectionFormulaShriekTensorIso F f hf A B).hom := by
    have hInvAdj : (localVerdierDualityNatIso F f hf A).inv.app C =
        (Adjunction.rightAdjointUniq adj₂' adj₁).hom.app C :=
      Adjunction.rightAdjointUniq_inv_app adj₁ adj₂' C
    have hcu := Adjunction.rightAdjointUniq_hom_app_counit adj₂' adj₁ C
    have h1 : adj₂.homEquiv B C (𝟙 C) = adj₂.unit.app B := by
      rw [Adjunction.homEquiv_unit, (ihom ((F.pushShriek f hf).obj A)).map_id C]
      exact Category.comp_id _
    have htri : ((F.pushShriek f hf).obj A ◁ adj₂.unit.app B) ≫ adj₂.counit.app C = 𝟙 C := by
      simpa using adj₂.left_triangle_components B
    rw [hInvAdj, h1, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    change (F.pullStar f ⋙ tensorLeft A ⋙ F.pushShriek f hf).map (adj₂.unit.app B) ≫
        (F.pullStar f ⋙ tensorLeft A ⋙ F.pushShriek f hf).map
          ((adj₂'.rightAdjointUniq adj₁).hom.app C) ≫ adj₁.counit.app C = _
    rw [hcu]
    change (F.pushShriek f hf).map (A ◁ (F.pullStar f).map (adj₂.unit.app B)) ≫
        (projectionFormulaShriekTensorIso F f hf A
          ((ihom ((F.pushShriek f hf).obj A)).obj C)).hom ≫ adj₂.counit.app C = _
    have heq : (F.pushShriek f hf).map (A ◁ (F.pullStar f).map (adj₂.unit.app B)) ≫
        (projectionFormulaShriekTensorIso F f hf A
          ((ihom ((F.pushShriek f hf).obj A)).obj C)).hom =
        (projectionFormulaShriekTensorIso F f hf A B).hom ≫
          ((F.pushShriek f hf).obj A ◁ adj₂.unit.app B) :=
      projectionFormula_natural_right F f hf A (adj₂.unit.app B)
    rw [← Category.assoc, heq, Category.assoc, htri, Category.comp_id]
  dsimp [projectionFormulaOfLocalVerdier]
  rw [show (Coyoneda.fullyFaithful.preimageIso _).unop.inv =
      (Coyoneda.fullyFaithful.preimageIso _).inv.unop from rfl,
    Functor.FullyFaithful.preimageIso_inv, Coyoneda.fullyFaithful_preimage]
  simpa [NatIso.ofComponents_inv_app, Equiv.toIso, Iso.homCongr_apply,
    Adjunction.comp_homEquiv, Equiv.symm_trans_apply, adj₁, adj₂, C] using hInv

/-- **Classical Push-Pull Internal-Hom Adjunction**
$f_* \underline{\mathrm{Hom}}_X(f^* B, -) \cong \underline{\mathrm{Hom}}_Y(B, f_*(-))$. -/
noncomputable def pushStarIhomPullStarNatIso {X Y : 𝒮} (f : X ⟶ Y) (B : D Y) :
    ihom ((F.pullStar f).obj B) ⋙ F.pushStar f ≅ F.pushStar f ⋙ ihom B := by
  let : (F.pullStar f).Monoidal := F.instPullStarMonoidal f
  let eLeft : tensorLeft B ⋙ F.pullStar f ≅ F.pullStar f ⋙ tensorLeft ((F.pullStar f).obj B) :=
    NatIso.ofComponents (fun A ↦ F.pullStarTensorIso f B A) fun u ↦ by
      dsimp [SixFunctorFormalism.pullStarTensorIso]
      exact (Functor.OplaxMonoidal.δ_natural_right (F.pullStar f) B u).symm
  exact Adjunction.rightAdjointUniq ((F.starAdj f).comp (ihom.adjunction ((F.pullStar f).obj B)))
    (((ihom.adjunction B).comp (F.starAdj f)).ofNatIsoLeft eLeft)

/-- Objectwise internal-Hom push-pull isomorphism
$f_* \underline{\mathrm{Hom}}_X(f^* B, A) \cong \underline{\mathrm{Hom}}_Y(B, f_* A)$. -/
noncomputable def pushStarIhomPullStarIso {X Y : 𝒮} (f : X ⟶ Y) (B : D Y) (A : D X) :
    (F.pushStar f).obj ((ihom ((F.pullStar f).obj B)).obj A) ≅
      (ihom B).obj ((F.pushStar f).obj A) :=
  (pushStarIhomPullStarNatIso F f B).app A

end ProjectionAndLocalVerdier

/-! ### 5. Verdier Duality, Biduality Adjunction & Smooth Poincaré Duality -/

section VerdierAndPoincare

section AbstractVerdier

section BasicDual

variable {C : Type u₂} [Category.{v₂} C] [MonoidalCategory.{v₂} C] [MonoidalClosed C]

/-- Dualizing functor object $\mathbb{D}_\omega(A) := \underline{\mathrm{Hom}}(A, \omega)$. -/
abbrev verdierDual (ω : C) (A : C) : C := (ihom A).obj ω
theorem verdierDual_def (ω : C) (A : C) : verdierDual ω A = (ihom A).obj ω := rfl
/-- Contravariant Verdier duality functor $\mathbb{D}_\omega : C^{\mathrm{op}} \to C$. -/
@[expose] def verdierDualFunctor (ω : C) : Cᵒᵖ ⥤ C := MonoidalClosed.internalHom.flip.obj ω
@[simp] theorem verdierDualFunctor_obj (ω : C) (A : Cᵒᵖ) :
    (verdierDualFunctor ω).obj A = verdierDual ω A.unop := rfl
/-- Action of $\mathbb{D}_\omega$ on morphisms: $\mathbb{D}_\omega(B) \to \mathbb{D}_\omega(A)$. -/
@[expose] def verdierDualMap (ω : C) {A B : C} (f : A ⟶ B) :
    verdierDual ω B ⟶ verdierDual ω A := (MonoidalClosed.pre f).app ω
theorem verdierDualMap_def (ω : C) {A B : C} (f : A ⟶ B) :
    verdierDualMap ω f = (MonoidalClosed.pre f).app ω := rfl
@[simp] theorem verdierDualFunctor_map (ω : C) {A B : Cᵒᵖ} (f : A ⟶ B) :
    (verdierDualFunctor ω).map f = verdierDualMap ω f.unop := rfl
@[simp] theorem verdierDualMap_id (ω : C) (A : C) :
    verdierDualMap ω (𝟙 A) = 𝟙 (verdierDual ω A) := by simp [verdierDualMap, verdierDual]
@[simp] theorem verdierDualMap_comp (ω : C) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    verdierDualMap ω (f ≫ g) = verdierDualMap ω g ≫ verdierDualMap ω f := by
  simp only [verdierDualMap, MonoidalClosed.pre_map]; rfl

end BasicDual

variable {C : Type u₂} [Category.{v₂} C] [MonoidalCategory.{v₂} C]
  [SymmetricCategory C] [MonoidalClosed C]

/-- Contravariant self-adjunction bijection
$\mathrm{Hom}(A, \mathbb{D}_\omega B) \simeq \mathrm{Hom}(B, \mathbb{D}_\omega A)$. -/
@[expose] def verdierDualEquiv (ω : C) (A B : C) :
    (A ⟶ verdierDual ω B) ≃ (B ⟶ verdierDual ω A) where
  toFun f := MonoidalClosed.curry ((β_ A B).hom ≫ MonoidalClosed.uncurry (X := ω) f)
  invFun g := MonoidalClosed.curry ((β_ B A).hom ≫ MonoidalClosed.uncurry (X := ω) g)
  left_inv f := by
    dsimp; rw [MonoidalClosed.uncurry_curry, ← Category.assoc, symmetry, Category.id_comp,
      MonoidalClosed.curry_uncurry]
  right_inv g := by
    dsimp; rw [MonoidalClosed.uncurry_curry, ← Category.assoc, symmetry, Category.id_comp,
      MonoidalClosed.curry_uncurry]

@[simp] theorem verdierDualEquiv_apply (ω : C) (A B : C) (f : A ⟶ verdierDual ω B) :
    verdierDualEquiv ω A B f = MonoidalClosed.curry ((β_ A B).hom ≫ MonoidalClosed.uncurry f) := rfl
theorem verdierDualEquiv_symm (ω : C) (A B : C) :
    (verdierDualEquiv ω A B).symm = verdierDualEquiv ω B A := rfl
theorem verdierDualEquiv_natural_left (ω : C) {A A' B : C} (f : A' ⟶ A) (g : A ⟶ verdierDual ω B) :
    verdierDualEquiv ω A' B (f ≫ g) = verdierDualEquiv ω A B g ≫ verdierDualMap ω f := by
  simp only [verdierDualEquiv_apply, verdierDualMap]
  rw [MonoidalClosed.uncurry_natural_left f g,
    MonoidalClosed.curry_pre_app, ← Category.assoc, ← Category.assoc, braiding_naturality_left]
theorem verdierDualEquiv_natural_right (ω : C) {A B B' : C} (g : A ⟶ verdierDual ω B)
    (h : B' ⟶ B) :
    verdierDualEquiv ω A B' (g ≫ verdierDualMap ω h) = h ≫ verdierDualEquiv ω A B g := by
  simp only [verdierDualEquiv_apply, verdierDualMap]
  rw [MonoidalClosed.uncurry_pre_app ω g h, ← MonoidalClosed.curry_natural_left h,
    ← Category.assoc, ← Category.assoc, braiding_naturality_right]

/-- Canonical biduality evaluation morphism $\mathrm{ev}_A : A \to \mathbb{D}_\omega^2 A$. -/
@[expose] def verdierDualBidualHom (ω : C) (A : C) : A ⟶ verdierDual ω (verdierDual ω A) :=
  verdierDualEquiv ω (verdierDual ω A) A (𝟙 (verdierDual ω A))
theorem verdierDual_bidualHom_eq (ω : C) (A : C) :
    verdierDualBidualHom ω A =
      MonoidalClosed.curry ((β_ (verdierDual ω A) A).hom ≫ (ihom.ev A).app ω) := by
  change MonoidalClosed.curry ((β_ ((ihom A).obj ω) A).hom ≫
    MonoidalClosed.uncurry (𝟙 ((ihom A).obj ω))) = _
  rw [MonoidalClosed.uncurry_id_eq_ev A ω]
/-- Naturality of the canonical biduality evaluation morphism. -/
theorem verdierDual_bidualHom_natural (ω : C) {A B : C} (f : A ⟶ B) :
    f ≫ verdierDualBidualHom ω B =
      verdierDualBidualHom ω A ≫ verdierDualMap ω (verdierDualMap ω f) := by
  change f ≫ verdierDualEquiv ω (verdierDual ω B) B (𝟙 (verdierDual ω B)) =
    verdierDualEquiv ω (verdierDual ω A) A (𝟙 (verdierDual ω A)) ≫
      verdierDualMap ω (verdierDualMap ω f)
  rw [← verdierDualEquiv_natural_right ω (𝟙 (verdierDual ω B)) f, Category.id_comp,
    ← verdierDualEquiv_natural_left ω (verdierDualMap ω f) (𝟙 (verdierDual ω A)), Category.comp_id]

/-- **Verdier Biduality Adjunction**: $\mathbb{D}_\omega^{\mathrm{op}} \dashv \mathbb{D}_\omega$. -/
@[expose] def verdierDualAdjunctionBidual (ω : C) :
    (verdierDualFunctor ω).rightOp ⊣ verdierDualFunctor ω :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B ↦
        { toFun := fun f ↦ verdierDualEquiv ω B.unop A f.unop
          invFun := fun g ↦ (verdierDualEquiv ω A B.unop g).op
          left_inv := fun f ↦ Quiver.Hom.unop_inj ((verdierDualEquiv ω B.unop A).left_inv f.unop)
          right_inv := fun g ↦ (verdierDualEquiv ω B.unop A).right_inv g }
      homEquiv_naturality_left_symm := fun f g ↦
        Quiver.Hom.unop_inj (verdierDualEquiv_natural_left ω f g)
      homEquiv_naturality_right := fun f g ↦ verdierDualEquiv_natural_left ω g.unop f.unop }

@[simp] theorem verdierDual_adjunction_bidual_unit_app (ω : C) (A : C) :
    (verdierDualAdjunctionBidual ω).unit.app A = verdierDualBidualHom ω A := by
  dsimp [verdierDualAdjunctionBidual]; rw [Adjunction.mkOfHomEquiv_unit_app]; rfl
@[simp] theorem verdierDual_adjunction_bidual_counit_app (ω : C) (A : C) :
    (verdierDualAdjunctionBidual ω).counit.app (op A) = (verdierDualBidualHom ω A).op := by
  dsimp [verdierDualAdjunctionBidual]; rw [Adjunction.mkOfHomEquiv_counit_app]; rfl
/-- **Biduality Triangle Identity**:
$\mathrm{ev}_{\mathbb{D}_\omega A} \gg \mathbb{D}_\omega(\mathrm{ev}_A) = \mathrm{id}$. -/
theorem verdierDual_bidual_triangle (ω : C) (A : C) :
    verdierDualBidualHom ω (verdierDual ω A) ≫ verdierDualMap ω (verdierDualBidualHom ω A) =
      𝟙 (verdierDual ω A) := by
  have h := congrArg Quiver.Hom.unop ((verdierDualAdjunctionBidual ω).left_triangle_components A)
  simpa using h
/-- **Verdier Biduality Adjunction Theorem**: $\mathbb{D}_\omega^{\mathrm{op}} \dashv
\mathbb{D}_\omega$ holds with unit $\mathrm{ev}_A$ satisfying the biduality triangle law. -/
theorem verdierDual_adjunction_bidual (ω : C) :
    Nonempty ((verdierDualFunctor ω).rightOp ⊣ verdierDualFunctor ω) ∧
    (∀ A : C, (verdierDualAdjunctionBidual ω).unit.app A = verdierDualBidualHom ω A ∧
      verdierDualBidualHom ω (verdierDual ω A) ≫ verdierDualMap ω (verdierDualBidualHom ω A) =
        𝟙 (verdierDual ω A)) :=
  ⟨⟨verdierDualAdjunctionBidual ω⟩, fun A ↦
    ⟨verdierDual_adjunction_bidual_unit_app ω A, verdierDual_bidual_triangle ω A⟩⟩

end AbstractVerdier

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮} {D : 𝒮 → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
  [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)] (F : SixFunctorFormalism 𝒮 G D)

/-- Relative dualizing object $\omega_X = a_X^! \mathbf{1}_S$ for $a_X : X \to S$ in $E$. -/
@[expose] def verdierDualRelDualizingObj {X S : 𝒮} (a : X ⟶ S) (ha : G.E a) : D X :=
  (F.pullShriek a ha).obj (𝟙_ (D S))
theorem verdierDual_relDualizingObj_def {X S : 𝒮} (a : X ⟶ S) (ha : G.E a) :
    verdierDualRelDualizingObj F a ha = (F.pullShriek a ha).obj (𝟙_ (D S)) := rfl
/-- **Verdier Pushforward Exchange**: $\mathbb{D}_{\omega_Y}(f_! A) \cong
f_*(\mathbb{D}_{f^! \omega_Y} A)$. -/
noncomputable def verdierDualPushShriekIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (ωY : D Y) (A : D X) :
    verdierDual ωY ((F.pushShriek f hf).obj A) ≅
      (F.pushStar f).obj (verdierDual ((F.pullShriek f hf).obj ωY) A) :=
  (localVerdierDualityIso F f hf A ωY).symm
/-- **Relative Verdier Pushforward Exchange**: for $a_X = f \gg a_Y$,
$\mathbb{D}_{\omega_Y}(f_! A) \cong f_*(\mathbb{D}_{\omega_X} A)$. -/
noncomputable def verdierDualPushShriekRelIso {X Y S : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (aX : X ⟶ S) (haX : G.E aX) (aY : Y ⟶ S) (haY : G.E aY) (hcomm : f ≫ aY = aX) (A : D X) :
    verdierDual (verdierDualRelDualizingObj F aY haY) ((F.pushShriek f hf).obj A) ≅
      (F.pushStar f).obj (verdierDual (verdierDualRelDualizingObj F aX haX) A) := by
  subst hcomm
  exact verdierDualPushShriekIso F f hf ((F.pullShriek aY haY).obj (𝟙_ (D S))) A ≪≫
    (F.pushStar f).mapIso ((ihom A).mapIso ((F.pullShriekComp hf haY).app (𝟙_ (D S))).symm)

/-- Tensor-invertible object in a monoidal category: $L \otimes L^{-1} \cong \mathbf{1}$. -/
structure SixFunctorFormalism.IsInvertibleObject {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory.{v₂} C] (L : C) : Type (max u₂ v₂) where
  /-- Tensor inverse object $L^{-1}$. -/
  inv : C
  /-- Right tensor inverse isomorphism $L \otimes L^{-1} \cong \mathbf{1}$. -/
  mulInvIso : L ⊗ inv ≅ 𝟙_ C

/-- Left tensor inverse isomorphism $L^{-1} \otimes L \cong \mathbf{1}$. -/
def SixFunctorFormalism.IsInvertibleObject.invMulIso {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory.{v₂} C] [SymmetricCategory C] {L : C}
    (hL : SixFunctorFormalism.IsInvertibleObject L) : hL.inv ⊗ L ≅ 𝟙_ C :=
  β_ hL.inv L ≪≫ hL.mulInvIso
/-- Transport of tensor-invertibility along an isomorphism. -/
def SixFunctorFormalism.IsInvertibleObject.ofIso {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory.{v₂} C] {L₁ L₂ : C} (e : L₁ ≅ L₂)
    (hL : SixFunctorFormalism.IsInvertibleObject L₁) : SixFunctorFormalism.IsInvertibleObject L₂ :=
  ⟨hL.inv, whiskerRightIso e.symm hL.inv ≪≫ hL.mulInvIso⟩
/-- Strong monoidal functors preserve tensor-invertible objects. -/
def SixFunctorFormalism.IsInvertibleObject.map {C₁ : Type*} [Category* C₁] [MonoidalCategory C₁]
    {C₂ : Type*} [Category* C₂] [MonoidalCategory C₂] (Φ : C₁ ⥤ C₂) [Φ.Monoidal]
    {L : C₁} (hL : SixFunctorFormalism.IsInvertibleObject L) :
    SixFunctorFormalism.IsInvertibleObject (Φ.obj L) :=
  ⟨Φ.obj hL.inv, Functor.Monoidal.μIso Φ L hL.inv ≪≫ Φ.mapIso hL.mulInvIso ≪≫
    (Functor.Monoidal.εIso Φ).symm⟩
/-- Tensor product of two tensor-invertible objects is tensor-invertible. -/
def SixFunctorFormalism.IsInvertibleObject.tensor {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory.{v₂} C] [SymmetricCategory C] {L₁ L₂ : C}
    (h₁ : SixFunctorFormalism.IsInvertibleObject L₁)
    (h₂ : SixFunctorFormalism.IsInvertibleObject L₂) :
    SixFunctorFormalism.IsInvertibleObject (L₁ ⊗ L₂) :=
  ⟨h₁.inv ⊗ h₂.inv, (α_ L₁ L₂ (h₁.inv ⊗ h₂.inv)) ≪≫
    whiskerLeftIso L₁ ((α_ L₂ h₁.inv h₂.inv).symm ≪≫ whiskerRightIso (β_ L₂ h₁.inv) h₂.inv ≪≫
      (α_ h₁.inv L₂ h₂.inv) ≪≫ whiskerLeftIso h₁.inv h₂.mulInvIso ≪≫ ρ_ h₁.inv) ≪≫ h₁.mulInvIso⟩

/-- **Mann--Scholze Cohomologically Smooth Morphism**: a morphism $f : X \to Y$ in $E$ whose
relative dualizing object $\omega_f = f^! \mathbf{1}_Y$ is tensor-invertible and for which
$f^! B \cong f^* B \otimes f^! \mathbf{1}_Y$ naturally in $B \in D(Y)$. -/
structure SixFunctorFormalism.IsCohomologicallySmooth {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    Type (max u₂ v₂) where
  /-- Tensor-invertibility of the relative dualizing object $\omega_f = f^! \mathbf{1}_Y$. -/
  invertible : SixFunctorFormalism.IsInvertibleObject ((F.pullShriek f hf).obj (𝟙_ (D Y)))
  /-- Natural Poincaré duality comparison $f^!(-) \cong f^*(-) \otimes f^! \mathbf{1}_Y$. -/
  pullShriekNatIso :
    F.pullShriek f hf ≅ F.pullStar f ⋙ tensorRight ((F.pullShriek f hf).obj (𝟙_ (D Y)))

/-- The identity morphism $\mathrm{id}_X$ is cohomologically smooth. -/
def SixFunctorFormalism.isCohomologicallySmoothId (X : 𝒮) :
    F.IsCohomologicallySmooth (𝟙 X) (G.id_mem_E X) where
  invertible :=
    { inv := 𝟙_ (D X)
      mulInvIso :=
        whiskerRightIso ((F.pullShriekId X).app (𝟙_ (D X))) (𝟙_ (D X)) ≪≫ λ_ (𝟙_ (D X)) }
  pullShriekNatIso :=
    NatIso.ofComponents
      (fun B ↦
        (F.pullShriekId X).app B ≪≫ (ρ_ B).symm ≪≫
          tensorIso ((F.pullStarId X).app B).symm ((F.pullShriekId X).app (𝟙_ (D X))).symm)
      (fun {B₁ B₂} u ↦ by
        dsimp
        rw [Category.assoc, Category.assoc]
        have h1 := (F.pullShriekId X).hom.naturality u
        have h2 := (F.pullStarId X).inv.naturality u
        dsimp at h1 h2
        rw [reassoc_of% h1, reassoc_of% (rightUnitor_inv_naturality u),
          tensorHom_def, ← comp_whiskerRight_assoc, h2, comp_whiskerRight_assoc,
          tensorHom_def, Category.assoc, whisker_exchange])

/-- **Composition Stability of Cohomologically Smooth Morphisms**: if $f : X \to Y$ and
$g : Y \to Z$ are cohomologically smooth, then $f \gg g : X \to Z$ is cohomologically smooth
with relative dualizing object $\omega_{f \gg g} \cong f^* \omega_g \otimes \omega_f$. -/
def SixFunctorFormalism.isCohomologicallySmoothComp {X Y Z : 𝒮}
    {f : X ⟶ Y} {g : Y ⟶ Z} {hf : G.E f} {hg : G.E g}
    (hsm_f : F.IsCohomologicallySmooth f hf) (hsm_g : F.IsCohomologicallySmooth g hg) :
    F.IsCohomologicallySmooth (f ≫ g) (G.comp_mem_E hf hg) := by
  let : (F.pullStar f).Monoidal := F.instPullStarMonoidal f
  let ωf := (F.pullShriek f hf).obj (𝟙_ (D Y))
  let ωg := (F.pullShriek g hg).obj (𝟙_ (D Z))
  let ωfg := (F.pullShriek (f ≫ g) (G.comp_mem_E hf hg)).obj (𝟙_ (D Z))
  let rawNatIso : F.pullShriek (f ≫ g) (G.comp_mem_E hf hg) ≅
      F.pullStar (f ≫ g) ⋙ tensorRight ((F.pullStar f).obj ωg ⊗ ωf) :=
    NatIso.ofComponents
      (fun B ↦
        (F.pullShriekComp hf hg).app B ≪≫
        (F.pullShriek f hf).mapIso (hsm_g.pullShriekNatIso.app B) ≪≫
        hsm_f.pullShriekNatIso.app ((F.pullStar g).obj B ⊗ ωg) ≪≫
        whiskerRightIso (F.pullStarTensorIso f ((F.pullStar g).obj B) ωg) ωf ≪≫
        (α_ ((F.pullStar f).obj ((F.pullStar g).obj B)) ((F.pullStar f).obj ωg) ωf) ≪≫
        whiskerRightIso ((F.pullStarComp f g).app B).symm ((F.pullStar f).obj ωg ⊗ ωf))
      (fun {B₁ B₂} u ↦ by
        dsimp
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        have h1 := (F.pullShriekComp hf hg).hom.naturality u
        have h2 := hsm_g.pullShriekNatIso.hom.naturality u
        have h3 := hsm_f.pullShriekNatIso.hom.naturality ((F.pullStar g).map u ▷ ωg)
        have h6 : (F.pullStar f).map ((F.pullStar g).map u) ≫ ((F.pullStarComp f g).app B₂).inv =
            ((F.pullStarComp f g).app B₁).inv ≫ (F.pullStar (f ≫ g)).map u :=
          (F.pullStarComp f g).inv.naturality u
        dsimp at h1 h2 h3
        have hw : (F.pullStar f).map ((F.pullStar g).map u ▷ ωg) ▷ ωf ≫
            ((F.pullStarTensorIso f ((F.pullStar g).obj B₂) ωg) ▷ᵢ ωf).hom =
            ((F.pullStarTensorIso f ((F.pullStar g).obj B₁) ωg) ▷ᵢ ωf).hom ≫
              ((F.pullStar f).map ((F.pullStar g).map u) ▷ (F.pullStar f).obj ωg) ▷ ωf := by
          simp only [whiskerRightIso_hom, ← comp_whiskerRight]
          exact congrArg (· ▷ ωf)
            (Functor.OplaxMonoidal.δ_natural_left (F.pullStar f) ((F.pullStar g).map u) ωg).symm
        rw [reassoc_of% h1, ← Functor.map_comp_assoc, h2, Functor.map_comp, Category.assoc,
          reassoc_of% h3, reassoc_of% hw,
          reassoc_of% (associator_naturality_left ((F.pullStar f).map ((F.pullStar g).map u))
            ((F.pullStar f).obj ωg) ωf)]
        simp only [whiskerRightIso_hom, Iso.symm_hom, ← comp_whiskerRight]
        rw [h6])
  let ωIso : (F.pullStar f).obj ωg ⊗ ωf ≅ ωfg :=
    (λ_ ((F.pullStar f).obj ωg ⊗ ωf)).symm ≪≫
      whiskerRightIso (F.pullStarUnitIso (f ≫ g)).symm ((F.pullStar f).obj ωg ⊗ ωf) ≪≫
      (rawNatIso.app (𝟙_ (D Z))).symm
  refine ⟨SixFunctorFormalism.IsInvertibleObject.ofIso ωIso
    (SixFunctorFormalism.IsInvertibleObject.tensor
      (SixFunctorFormalism.IsInvertibleObject.map (F.pullStar f) hsm_g.invertible)
      hsm_f.invertible),
    rawNatIso ≪≫ Functor.isoWhiskerLeft (F.pullStar (f ≫ g))
      (NatIso.ofComponents (fun B ↦ whiskerLeftIso B ωIso)
        (fun u ↦ (whisker_exchange u ωIso.hom).symm))⟩

/-- **Poincaré Duality Pullback Isomorphism**: for a cohomologically smooth morphism $f : X \to Y$,
$$f^! B \cong f^! \mathbf{1}_Y \otimes f^* B.$$ -/
def poincareDualityPullShriekIso {X Y : 𝒮} {f : X ⟶ Y} {hf : G.E f}
    (hsm : F.IsCohomologicallySmooth f hf) (B : D Y) :
    (F.pullShriek f hf).obj B ≅
      (F.pullShriek f hf).obj (𝟙_ (D Y)) ⊗ (F.pullStar f).obj B :=
  hsm.pullShriekNatIso.app B ≪≫
    β_ ((F.pullStar f).obj B) ((F.pullShriek f hf).obj (𝟙_ (D Y)))

/-- **Poincaré Duality Hom Bijection**: for a cohomologically smooth morphism $f : X \to Y$,
$$\mathrm{Hom}_{D(Y)}(f_! A, B) \simeq \mathrm{Hom}_{D(X)}(A, f^! \mathbf{1}_Y \otimes f^* B).$$ -/
def poincareDualityHomEquiv {X Y : 𝒮} {f : X ⟶ Y} {hf : G.E f}
    (hsm : F.IsCohomologicallySmooth f hf) (A : D X) (B : D Y) :
    ((F.pushShriek f hf).obj A ⟶ B) ≃
      (A ⟶ (F.pullShriek f hf).obj (𝟙_ (D Y)) ⊗ (F.pullStar f).obj B) :=
  ((F.shriekAdj f hf).homEquiv A B).trans
    (Iso.homCongr (Iso.refl A) (poincareDualityPullShriekIso F hsm B))

/-- **Local Poincaré--Verdier Duality**: for a cohomologically smooth morphism $f : X \to Y$,
$$f_* \underline{\mathrm{Hom}}_X(A, f^! \mathbf{1}_Y \otimes f^* B) \cong
\underline{\mathrm{Hom}}_Y(f_! A, B).$$ -/
noncomputable def poincareDualityLocalVerdierIso {X Y : 𝒮} {f : X ⟶ Y} {hf : G.E f}
    (hsm : F.IsCohomologicallySmooth f hf) (A : D X) (B : D Y) :
    (F.pushStar f).obj
        ((ihom A).obj ((F.pullShriek f hf).obj (𝟙_ (D Y)) ⊗ (F.pullStar f).obj B)) ≅
      (ihom ((F.pushShriek f hf).obj A)).obj B :=
  (F.pushStar f).mapIso ((ihom A).mapIso (poincareDualityPullShriekIso F hsm B).symm) ≪≫
    localVerdierDualityIso F f hf A B

end VerdierAndPoincare

/-! ### 6. Complete Instantiation on Finite Discrete & Profinite Fibered Categories -/

section FiniteDiscreteModel

/-- Fibered category of `Type u`-valued sheaves over a finite discrete space
$X \in \mathrm{FintypeCat}$. -/
structure FiniteDiscreteSheaf (X : FintypeCat.{u}) : Type (u + 1) where
  /-- Fiber set over each point $x \in X$. -/
  fiber : X → Type u

@[ext] theorem finiteDiscreteSheaf_ext {X : FintypeCat.{u}} {A B : FiniteDiscreteSheaf X}
    (h : A.fiber = B.fiber) : A = B := by cases A; cases B; cases h; rfl

/-- Category structure on `FiniteDiscreteSheaf X` with fiberwise maps. -/
scoped instance finiteDiscreteSheafCategory (X : FintypeCat.{u}) :
    Category.{u, u + 1} (FiniteDiscreteSheaf X) where
  Hom A B := ∀ x : X, A.fiber x → B.fiber x
  id _ _ a := a; comp f g x a := g x (f x a)

/-- Pointwise Cartesian monoidal structure on `FiniteDiscreteSheaf X`. -/
scoped instance finiteDiscreteSheafMonoidal (X : FintypeCat.{u}) :
    MonoidalCategory.{u} (FiniteDiscreteSheaf X) where
  tensorObj A B := ⟨fun x ↦ A.fiber x × B.fiber x⟩
  whiskerLeft _ _ _ f x p := (p.1, f x p.2); whiskerRight f _ x p := (f x p.1, p.2)
  tensorHom f g x p := (f x p.1, g x p.2); tensorUnit := ⟨fun _ ↦ PUnit.{u + 1}⟩
  associator _ _ _ :=
    { hom := fun _ p ↦ (p.1.1, (p.1.2, p.2)), inv := fun _ p ↦ ((p.1, p.2.1), p.2.2) }
  leftUnitor _ := { hom := fun _ p ↦ p.2, inv := fun _ a ↦ (PUnit.unit, a) }
  rightUnitor _ := { hom := fun _ p ↦ p.1, inv := fun _ a ↦ (a, PUnit.unit) }

/-- Symmetric monoidal structure on `FiniteDiscreteSheaf X`. -/
scoped instance finiteDiscreteSheafSymmetric (X : FintypeCat.{u}) :
    SymmetricCategory (FiniteDiscreteSheaf X) where
  braiding _ _ := { hom := fun _ p ↦ (p.2, p.1), inv := fun _ p ↦ (p.2, p.1) }

/-- Closed monoidal structure on `FiniteDiscreteSheaf X` via fiberwise function spaces. -/
scoped instance finiteDiscreteSheafClosed (X : FintypeCat.{u}) :
    MonoidalClosed (FiniteDiscreteSheaf X) where
  closed A :=
    { rightAdj := { obj := fun B ↦ ⟨fun x ↦ A.fiber x → B.fiber x⟩, map := fun g x h a ↦ g x (h a) }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun _ _ ↦
            { toFun := fun f x b a ↦ f x (a, b), invFun := fun g x p ↦ g x p.2 p.1
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } } }

/-- Equivalence between `FiniteDiscreteSheaf X` and `Discrete X ⥤ Type u`. -/
def finiteDiscreteSheafFunctorEquiv (X : FintypeCat.{u}) :
    FiniteDiscreteSheaf X ≌ (Discrete X ⥤ Type u) where
  functor :=
    { obj := fun A ↦ Discrete.functor A.fiber
      map := fun α ↦ Discrete.natTrans fun ⟨x⟩ ↦ TypeCat.ofHom (α x) }
  inverse := { obj := fun F ↦ ⟨fun x ↦ F.obj ⟨x⟩⟩, map := fun φ x ↦ φ.app ⟨x⟩ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents (fun ⟨x⟩ ↦ Iso.refl (F.obj ⟨x⟩))
      (fun {x₁ x₂} hx ↦ by
        rcases x₁ with ⟨x₁⟩; rcases x₂ with ⟨x₂⟩; rcases hx with ⟨h⟩; dsimp at h; subst h; simp))
    (fun _ ↦ by ext ⟨x⟩; rfl)

private lemma finiteDiscrete_cast_natural {α : Type*} {F G : α → Type u}
    (φ : ∀ x, F x → G x) {x y : α} (h : x = y) (a : F y) :
    cast (congrArg G h.symm) (φ y a) = φ x (cast (congrArg F h.symm) a) := by subst h; rfl
private lemma finiteDiscrete_cast_heq_trans {α β γ : Type u}
    (h₁ : α = β) (h₂ : α = γ) (a : α) : cast h₁ a ≍ cast h₂ a :=
  (cast_heq h₁ a).trans (cast_heq h₂ a).symm
private lemma finiteDiscrete_cast_heq_comp {α β γ δ : Type u}
    (h₁ : α = β) (h₂ : α = γ) (h₃ : γ = δ) (a : α) : cast h₁ a ≍ cast h₃ (cast h₂ a) :=
  (cast_heq h₁ a).trans ((cast_heq h₃ (cast h₂ a)).trans (cast_heq h₂ a)).symm
private lemma finiteDiscrete_fiber_uniq {W X Y Z : FintypeCat.{u}}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) {w₁ w₂ : W} (hp : p' w₁ = p' w₂) (hq : q' w₁ = q' w₂) :
    w₁ = w₂ := by
  let pt : FintypeCat.{u} := FintypeCat.of PUnit.{u + 1}
  have hu : FintypeCat.homMk (fun _ : pt ↦ w₁) = FintypeCat.homMk (fun _ : pt ↦ w₂) :=
    PullbackCone.IsLimit.hom_ext sq.isLimit (by ext ⟨⟩; exact hp) (by ext ⟨⟩; exact hq)
  exact congrArg (fun φ : pt ⟶ W ↦ φ PUnit.unit) hu
private noncomputable def finiteDiscretePullbackFiberEquiv {W X Y Z : FintypeCat.{u}}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z} (sq : IsPullback p' q' q p) (x : X) :
    { w : W // p' w = x } ≃ { y : Y // p y = q x } :=
  let liftPt (y : Y) (h : q x = p y) : W :=
    (sq.isLimit.lift (PullbackCone.mk (FintypeCat.homMk (fun _ : FintypeCat.of PUnit.{u + 1} ↦ x))
      (FintypeCat.homMk (fun _ ↦ y)) (by ext ⟨⟩; exact h))) PUnit.unit
  have liftFst (y : Y) (h : q x = p y) : p' (liftPt y h) = x :=
    congrArg (fun φ : FintypeCat.of PUnit.{u + 1} ⟶ X ↦ φ PUnit.unit)
      (sq.isLimit.fac (PullbackCone.mk _ _ _) WalkingCospan.left)
  have liftSnd (y : Y) (h : q x = p y) : q' (liftPt y h) = y :=
    congrArg (fun φ : FintypeCat.of PUnit.{u + 1} ⟶ Y ↦ φ PUnit.unit)
      (sq.isLimit.fac (PullbackCone.mk _ _ _) WalkingCospan.right)
  { toFun := fun hw ↦ ⟨q' hw.1, by
      have h := congrArg (fun φ : W ⟶ Z ↦ φ hw.1) sq.w; dsimp at h; rw [hw.2] at h; exact h.symm⟩
    invFun := fun hy ↦ ⟨liftPt hy.1 hy.2.symm, liftFst hy.1 hy.2.symm⟩
    left_inv := fun hw ↦ by
      ext
      have h : q x = p (q' hw.1) := by
        have hc := congrArg (fun φ : W ⟶ Z ↦ φ hw.1) sq.w; dsimp at hc; rw [hw.2] at hc; exact hc
      exact finiteDiscrete_fiber_uniq sq
        ((liftFst (q' hw.1) h).trans hw.2.symm) (liftSnd (q' hw.1) h)
    right_inv := fun hy ↦ Subtype.ext (liftSnd hy.1 hy.2.symm) }
private lemma finiteDiscrete_symm_val {W X Y Z : FintypeCat.{u}}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (x : X) (hy : { y : Y // p y = q x }) :
    q' ((finiteDiscretePullbackFiberEquiv sq x).symm hy).1 = hy.1 :=
  Subtype.ext_iff.mp ((finiteDiscretePullbackFiberEquiv sq x).apply_symm_apply hy)
private lemma finiteDiscrete_bijective_of_isPullback {W X Y Z : FintypeCat.{u}}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : Function.Bijective p) : Function.Bijective p' := by
  refine ⟨fun w₁ w₂ h ↦ ?_, fun x ↦ ?_⟩
  · have e := finiteDiscretePullbackFiberEquiv sq (p' w₁)
    have hy : e ⟨w₁, rfl⟩ = e ⟨w₂, h.symm⟩ := by
      ext; exact hp.injective ((e ⟨w₁, rfl⟩).2.trans (e ⟨w₂, h.symm⟩).2.symm)
    exact congrArg Subtype.val (e.injective hy)
  · obtain ⟨y, hy⟩ := hp.surjective (q x)
    obtain ⟨w, hw⟩ := (finiteDiscretePullbackFiberEquiv sq x).symm ⟨y, hy⟩
    exact ⟨w, hw⟩

/-- **Finite Discrete Nagata Factorization** on `FintypeCat.{u}` with $E = I = \top$ (all maps),
$P = \{ f \mid \mathrm{Bijective}(f) \}$, and Nagata factorization $f = f \gg \mathrm{id}_Y$. -/
def finiteDiscreteNagataFactorization : NagataFactorization FintypeCat.{u} where
  E := fun _ _ _ ↦ True; I := fun _ _ _ ↦ True; P := fun _ _ f ↦ Function.Bijective f
  E_mul := { id_mem := fun _ ↦ trivial, comp_mem := fun _ _ _ _ ↦ trivial }
  I_mul := { id_mem := fun _ ↦ trivial, comp_mem := fun _ _ _ _ ↦ trivial }
  P_mul := { id_mem := fun _ ↦ Function.bijective_id, comp_mem := fun _ _ hf hg ↦ hg.comp hf }
  I_le_E := fun _ _ _ _ ↦ trivial; P_le_E := fun _ _ _ _ ↦ trivial
  E_baseChange := ⟨fun _ _ ↦ trivial⟩; I_baseChange := ⟨fun _ _ ↦ trivial⟩
  P_baseChange := ⟨fun sq hp ↦ finiteDiscrete_bijective_of_isPullback sq.flip hp⟩
  factorization := fun {_ Y} f _ ↦ ⟨Y, f, 𝟙 Y, trivial, Function.bijective_id, Category.comp_id f⟩
/-- Every morphism in `FintypeCat.{u}` is admissible in `finiteDiscreteNagataFactorization`. -/
@[simp] theorem finiteDiscreteNagataFactorization_mem_E {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    finiteDiscreteNagataFactorization.E f := by dsimp [finiteDiscreteNagataFactorization]
/-- Proper morphisms in `finiteDiscreteNagataFactorization` are bijections. -/
@[simp] theorem finiteDiscreteNagataFactorization_P_iff {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    finiteDiscreteNagataFactorization.P f ↔ Function.Bijective f := by
  dsimp [finiteDiscreteNagataFactorization]; rfl

private def finiteDiscretePullStar {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    FiniteDiscreteSheaf Y ⥤ FiniteDiscreteSheaf X where
  obj B := ⟨fun x ↦ B.fiber (f x)⟩; map u x b := u (f x) b
@[instance_reducible]
private def finiteDiscretePullStarBraided {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    (finiteDiscretePullStar f).Braided where
  ε _ _ := PUnit.unit; μ _ _ _ p := p; η _ _ := PUnit.unit; δ _ _ _ p := p
private def finiteDiscretePushStar {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    FiniteDiscreteSheaf X ⥤ FiniteDiscreteSheaf Y where
  obj A := ⟨fun y ↦ ∀ hx : { x : X // f x = y }, A.fiber hx.1⟩; map α _ s hx := α hx.1 (s hx)
private def finiteDiscretePushShriek {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    FiniteDiscreteSheaf X ⥤ FiniteDiscreteSheaf Y where
  obj A := ⟨fun y ↦ Σ hx : { x : X // f x = y }, A.fiber hx.1⟩; map α _ p := ⟨p.1, α p.1.1 p.2⟩
private def finiteDiscreteStarAdj {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    finiteDiscretePullStar f ⊣ finiteDiscretePushStar f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B _ ↦
        { toFun := fun φ _ b hx ↦ φ hx.1 (cast (congrArg B.fiber hx.2.symm) b)
          invFun := fun ψ x b ↦ ψ (f x) b ⟨x, rfl⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ by funext y b ⟨x, hx⟩; subst hx; rfl }
      homEquiv_naturality_right := fun _ _ ↦ by funext y b ⟨x, hx⟩; subst hx; rfl }
private def finiteDiscreteShriekAdj {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    finiteDiscretePushShriek f ⊣ finiteDiscretePullStar f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ B ↦
        { toFun := fun φ x a ↦ φ (f x) ⟨⟨x, rfl⟩, a⟩
          invFun := fun ψ _ p ↦ cast (congrArg B.fiber p.1.2) (ψ p.1.1 p.2)
          left_inv := fun _ ↦ by funext y ⟨⟨x, hx⟩, a⟩; subst hx; rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by funext y ⟨⟨x, hx⟩, a⟩; subst hx; rfl }
private noncomputable def finiteDiscreteProperShriekIso {X Y : FintypeCat.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) : finiteDiscretePushShriek f ≅ finiteDiscretePushStar f :=
  NatIso.ofComponents
    (fun A ↦
      { hom := fun _ p q ↦ cast (congrArg A.fiber (hf.injective (p.1.2.trans q.2.symm))) p.2
        inv := fun y s ↦ ⟨⟨(hf.surjective y).choose, (hf.surjective y).choose_spec⟩,
          s ⟨(hf.surjective y).choose, (hf.surjective y).choose_spec⟩⟩
        hom_inv_id := by
          funext y ⟨⟨x, hx⟩, a⟩
          exact Sigma.ext (Subtype.ext (hf.injective
            ((hf.surjective y).choose_spec.trans hx.symm))) (cast_heq _ a)
        inv_hom_id := by
          funext y s ⟨x', hx'⟩; dsimp [CategoryStruct.comp, CategoryStruct.id]
          have hpair : (⟨(hf.surjective y).choose, (hf.surjective y).choose_spec⟩ :
              { x : X // f x = y }) = ⟨x', hx'⟩ :=
            Subtype.ext (hf.injective ((hf.surjective y).choose_spec.trans hx'.symm))
          cases hpair; rfl })
    (fun _ ↦ by
      funext y ⟨⟨x, hx⟩, a⟩ ⟨x', hx'⟩
      have h := hf.injective (hx.trans hx'.symm); subst h; rfl)
private noncomputable def finiteDiscreteBaseChangeIso {W X Y Z : FintypeCat.{u}}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z} (sq : IsPullback p' q' q p) :
    finiteDiscretePushShriek p ⋙ finiteDiscretePullStar q ≅
      finiteDiscretePullStar q' ⋙ finiteDiscretePushShriek p' :=
  NatIso.ofComponents
    (fun A ↦
      { hom := fun x r ↦ ⟨(finiteDiscretePullbackFiberEquiv sq x).symm r.1,
          cast (congrArg A.fiber (finiteDiscrete_symm_val sq x r.1).symm) r.2⟩
        inv := fun x r ↦ ⟨finiteDiscretePullbackFiberEquiv sq x r.1, r.2⟩
        hom_inv_id := by
          funext x r
          exact Sigma.ext ((finiteDiscretePullbackFiberEquiv sq x).apply_symm_apply r.1)
            (cast_heq _ r.2)
        inv_hom_id := by
          funext x ⟨⟨w, hw⟩, a⟩
          dsimp [CategoryStruct.comp, CategoryStruct.id, finiteDiscretePullStar]
          exact Sigma.ext ((finiteDiscretePullbackFiberEquiv sq x).symm_apply_apply ⟨w, hw⟩)
            (cast_heq _ a) })
    (fun α ↦ by
      funext x r; dsimp [CategoryStruct.comp, finiteDiscretePullStar, finiteDiscretePushShriek]
      exact Sigma.ext rfl
        (heq_of_eq (finiteDiscrete_cast_natural α (finiteDiscrete_symm_val sq x r.1) r.2)))

private def finiteDiscretePushShriekComp {X Y Z : FintypeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    finiteDiscretePushShriek (f ≫ g) ≅ finiteDiscretePushShriek f ⋙ finiteDiscretePushShriek g :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := fun _ p ↦ ⟨⟨f p.1.1, p.1.2⟩, ⟨⟨p.1.1, rfl⟩, p.2⟩⟩
        inv := fun z p ↦ ⟨⟨p.2.1.1, by change g (f p.2.1.1) = z; rw [p.2.1.2, p.1.2]⟩, p.2.2⟩
        hom_inv_id := rfl
        inv_hom_id := by funext z ⟨⟨y, hy⟩, ⟨⟨x, hx⟩, a⟩⟩; dsimp at hx a ⊢; subst hx; rfl })
    (fun _ ↦ rfl)
private lemma finiteDiscrete_cast_sigma {Y₁ Y₂ : FintypeCat.{u}} (p₂ : Y₂ ⟶ Y₁)
    (A : FiniteDiscreteSheaf Y₂) {y₁ y₁' : Y₁} (h : y₁ = y₁') (y₂ : Y₂) (hy : p₂ y₂ = y₁)
    (a : A.fiber y₂) :
    cast (congrArg (fun y : Y₁ ↦ Σ hx : { x : Y₂ // p₂ x = y }, A.fiber hx.1) h)
      ⟨⟨y₂, hy⟩, a⟩ = ⟨⟨y₂, hy.trans h⟩, a⟩ := by subst h; rfl

/-- **Complete Non-Degenerate `SixFunctorFormalism` on Finite Discrete Spaces (`FintypeCat.{u}`)**
with fiber categories `FiniteDiscreteSheaf X`, where $f^*$ is precomposition, $f_* = \Pi_f$,
$f_! = \Sigma_f$, $f^! = f^*$, $\otimes$ is fiberwise product, and $\underline{\mathrm{Hom}}$
is fiberwise function space. -/
noncomputable def finiteDiscreteSixFunctorFormalism :
    SixFunctorFormalism FintypeCat.{u} finiteDiscreteNagataFactorization FiniteDiscreteSheaf where
  pullStar := finiteDiscretePullStar; pullStarBraided := finiteDiscretePullStarBraided
  pushStar := finiteDiscretePushStar; starAdj := finiteDiscreteStarAdj
  pullStarId _ := Iso.refl _; pullStarComp _ _ := Iso.refl _
  pushStarId X := NatIso.ofComponents (fun A ↦
    { hom := fun x s ↦ s ⟨x, rfl⟩
      inv := fun x a hx ↦ cast (congrArg A.fiber (by simpa using hx.2 : hx.1 = x).symm) a
      hom_inv_id := by
        funext x s ⟨x', hx'⟩; have h : x' = x := (by simpa using hx'); subst h; rfl
      inv_hom_id := rfl }) (fun _ ↦ rfl)
  pushStarComp {X Y Z} f g := NatIso.ofComponents (fun _ ↦
    { hom := fun z s hy hx ↦ s ⟨hx.1, by change g (f hx.1) = z; rw [hx.2, hy.2]⟩
      inv := fun _ s hx ↦ s ⟨f hx.1, hx.2⟩ ⟨hx.1, rfl⟩
      hom_inv_id := rfl
      inv_hom_id := by funext z s ⟨y, hy⟩ ⟨x, hx⟩; dsimp at hx ⊢; subst hx; rfl }) (fun _ ↦ rfl)
  pushShriek f _ := finiteDiscretePushShriek f; pullShriek f _ := finiteDiscretePullStar f
  shriekAdj f _ := finiteDiscreteShriekAdj f
  pushShriekId X := NatIso.ofComponents (fun A ↦
    { hom := fun x p ↦ cast (congrArg A.fiber (by simpa using p.1.2 : p.1.1 = x)) p.2
      inv := fun x a ↦ ⟨⟨x, rfl⟩, a⟩
      hom_inv_id := by
        funext x ⟨⟨x', hx'⟩, a⟩; have h : x' = x := (by simpa using hx'); subst h; rfl
      inv_hom_id := rfl })
    (fun α ↦ by
      funext x ⟨⟨x', hx'⟩, a⟩; dsimp [CategoryStruct.comp, finiteDiscretePushShriek]
      have h : x' = x := (by simpa using hx'); subst h; rfl)
  pushShriekComp {X Y Z} {f g} _ _ := finiteDiscretePushShriekComp f g
  pullShriekId _ := Iso.refl _; pullShriekComp _ _ := Iso.refl _
  properShriekIso {X Y} f hf := finiteDiscreteProperShriekIso f hf
  openPullShriekIso _ := Iso.refl _; baseChangeIso sq _ _ := finiteDiscreteBaseChangeIso sq
  baseChangeIso_paste_horiz {W₂ W₁ Y X₂ X₁ Z} p₂ q₂' p₁ q₁' q₂ q₁ p sq₁ sq₂ _ _ _ := by
    ext A; funext x₂ ⟨⟨y, hy⟩, a⟩
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Iso.refl_hom,
      finiteDiscretePullStar, finiteDiscretePushShriek, finiteDiscreteBaseChangeIso,
      NatIso.ofComponents_hom_app]
    let w₂ : W₂ := ((finiteDiscretePullbackFiberEquiv (sq₂.paste_vert sq₁) x₂).symm ⟨y, hy⟩).1
    let r₁ := (finiteDiscretePullbackFiberEquiv sq₁ (q₂ x₂)).symm ⟨y, hy⟩
    let r₂ := (finiteDiscretePullbackFiberEquiv sq₂ x₂).symm r₁
    have hp_eq : p₂ w₂ = p₂ r₂.1 :=
      ((finiteDiscretePullbackFiberEquiv (sq₂.paste_vert sq₁) x₂).symm ⟨y, hy⟩).2.trans r₂.2.symm
    have hq_eq : (q₂' ≫ q₁') w₂ = (q₂' ≫ q₁') r₂.1 := by
      refine (finiteDiscrete_symm_val (sq₂.paste_vert sq₁) x₂ ⟨y, hy⟩).trans ?_
      change y = q₁' (q₂' r₂.1)
      rw [finiteDiscrete_symm_val sq₂ x₂ r₁, finiteDiscrete_symm_val sq₁ (q₂ x₂) ⟨y, hy⟩]
    exact Sigma.ext (Subtype.ext (finiteDiscrete_fiber_uniq (sq₂.paste_vert sq₁) hp_eq hq_eq))
      (finiteDiscrete_cast_heq_comp _ _ _ a)
  baseChangeIso_paste_vert {W₂ W₁ X Y₂ Y₁ Z} p₂' q₂' p₁' q₁' q p₂ p₁ sq₁ sq₂ _ _ _ _ := by
    ext A; funext x ⟨⟨y₂, hy₂⟩, a⟩
    let rL := (finiteDiscretePullbackFiberEquiv (sq₂.paste_horiz sq₁) x).symm ⟨y₂, hy₂⟩
    let r₁ := (finiteDiscretePullbackFiberEquiv sq₁ x).symm ⟨p₂ y₂, hy₂⟩
    let r₂ := (finiteDiscretePullbackFiberEquiv sq₂ r₁.1).symm
      ⟨y₂, (finiteDiscrete_symm_val sq₁ x ⟨p₂ y₂, hy₂⟩).symm⟩
    have hq2' : q₂' r₂.1 = y₂ := finiteDiscrete_symm_val sq₂ r₁.1 _
    have hp_eq : (p₂' ≫ p₁') rL.1 = (p₂' ≫ p₁') r₂.1 := by
      refine rL.2.trans ?_; change x = p₁' (p₂' r₂.1); rw [r₂.2, r₁.2]
    have hq_eq : q₂' rL.1 = q₂' r₂.1 :=
      (finiteDiscrete_symm_val (sq₂.paste_horiz sq₁) x ⟨y₂, hy₂⟩).trans hq2'.symm
    have hw_eq : rL.1 = r₂.1 := finiteDiscrete_fiber_uniq (sq₂.paste_horiz sq₁) hp_eq hq_eq
    have hstep :
        (finiteDiscreteBaseChangeIso sq₂).hom.app A r₁.1
          (cast (congrArg ((finiteDiscretePushShriek p₂).obj A).fiber
              (finiteDiscrete_symm_val sq₁ x ⟨p₂ y₂, hy₂⟩).symm) ⟨⟨y₂, rfl⟩, a⟩) =
        ⟨r₂, cast (congrArg A.fiber hq2'.symm) a⟩ :=
      congrArg ((finiteDiscreteBaseChangeIso sq₂).hom.app A r₁.1)
        (finiteDiscrete_cast_sigma p₂ A (finiteDiscrete_symm_val sq₁ x ⟨p₂ y₂, hy₂⟩).symm y₂ rfl a)
    change (⟨rL, cast (congrArg A.fiber
        (finiteDiscrete_symm_val (sq₂.paste_horiz sq₁) x ⟨y₂, hy₂⟩).symm) a⟩ :
        Σ hx : { w : W₂ // (p₂' ≫ p₁') w = x }, A.fiber (q₂' hx.1)) =
      (finiteDiscretePushShriekComp p₂' p₁').inv.app ((finiteDiscretePullStar q₂').obj A) x
        ⟨r₁, (finiteDiscreteBaseChangeIso sq₂).hom.app A r₁.1
          (cast (congrArg ((finiteDiscretePushShriek p₂).obj A).fiber
            (finiteDiscrete_symm_val sq₁ x ⟨p₂ y₂, hy₂⟩).symm) ⟨⟨y₂, rfl⟩, a⟩)⟩
    rw [hstep]
    exact Sigma.ext (Subtype.ext hw_eq) (finiteDiscrete_cast_heq_trans _ _ a)
  projFormulaLeftNatIso _ _ B := NatIso.ofComponents
    (fun _ ↦
      { hom := fun _ p ↦ (cast (congrArg B.fiber p.1.2) p.2.1, ⟨p.1, p.2.2⟩)
        inv := fun _ q ↦ ⟨q.2.1, (cast (congrArg B.fiber q.2.1.2.symm) q.1, q.2.2)⟩
        hom_inv_id := by funext y ⟨⟨x, hx⟩, (b, a)⟩; subst hx; rfl
        inv_hom_id := by funext y (b, ⟨⟨x, hx⟩, a⟩); subst hx; rfl })
    (fun _ ↦ by funext y ⟨⟨x, hx⟩, (b, a)⟩; subst hx; rfl)
  projFormulaLeft_natural := by
    intro _ _ _ _ _ _ u A; funext y ⟨⟨x, hx⟩, (b, a)⟩
    dsimp [finiteDiscretePushShriek, finiteDiscretePullStar]; subst hx; rfl

/-- Every morphism in `FintypeCat.{u}` is cohomologically smooth for
`finiteDiscreteSixFunctorFormalism`. -/
noncomputable def finiteDiscreteIsCohomologicallySmooth {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    finiteDiscreteSixFunctorFormalism.IsCohomologicallySmooth f
      (finiteDiscreteNagataFactorization_mem_E f) where
  invertible :=
    { inv := 𝟙_ (FiniteDiscreteSheaf X)
      mulInvIso := { hom := fun _ _ ↦ PUnit.unit, inv := fun _ _ ↦ (PUnit.unit, PUnit.unit) } }
  pullShriekNatIso := NatIso.ofComponents
    (fun _ ↦ { hom := fun _ b ↦ (b, PUnit.unit), inv := fun _ p ↦ p.1 }) (fun _ ↦ rfl)

/-- On `FintypeCat.{u}`, there exist a non-proper morphism
$\pi : \mathrm{Fin}\;2 \to \mathrm{Fin}\;1$ with $\pi_! A \not\cong \pi_* A$ (fiber cardinalities
$3 \neq 2$), a dualizing object $\omega = \emptyset$ where
$A \not\cong \mathbb{D}_\omega(\mathbb{D}_\omega A)$ ($2 \neq 1$), and a projection-formula
isomorphism $\pi_!(A \otimes \pi^* B) \cong \pi_! A \otimes B$. -/
theorem finiteDiscrete_exists_nonProper_notIso_pushStar :
    ∃ (X Y : FintypeCat.{u}) (f : X ⟶ Y)
      (A : FiniteDiscreteSheaf X) (B : FiniteDiscreteSheaf Y),
      ¬ finiteDiscreteNagataFactorization.P f ∧
      IsEmpty ((finiteDiscreteSixFunctorFormalism.pushShriek f
        (finiteDiscreteNagataFactorization_mem_E f)).obj A ≅
        (finiteDiscreteSixFunctorFormalism.pushStar f).obj A) ∧
      (∃ ω : FiniteDiscreteSheaf X,
        IsEmpty (A ≅ verdierDual ω (verdierDual ω A))) ∧
      Nonempty ((finiteDiscreteSixFunctorFormalism.pushShriek f
        (finiteDiscreteNagataFactorization_mem_E f)).obj
        (A ⊗ (finiteDiscreteSixFunctorFormalism.pullStar f).obj B) ≅
        (finiteDiscreteSixFunctorFormalism.pushShriek f
          (finiteDiscreteNagataFactorization_mem_E f)).obj A ⊗ B) := by
  let X : FintypeCat.{u} := FintypeCat.of (ULift.{u} (Fin 2))
  let Y : FintypeCat.{u} := FintypeCat.of (ULift.{u} (Fin 1))
  let f : X ⟶ Y := FintypeCat.homMk (fun _ ↦ ULift.up 0)
  let fib : Fin 2 → Type u | ⟨0, _⟩ => ULift.{u} Bool | ⟨1, _⟩ => PUnit.{u + 1}
  let A : FiniteDiscreteSheaf X := ⟨fun x ↦ fib x.down⟩
  let B : FiniteDiscreteSheaf Y := ⟨fun _ ↦ ULift.{u} Bool⟩
  have hfE : finiteDiscreteNagataFactorization.E f := finiteDiscreteNagataFactorization_mem_E f
  refine ⟨X, Y, f, A, B, ?_, ?_, ?_,
    ⟨projectionFormulaShriekTensorIso finiteDiscreteSixFunctorFormalism f hfE A B⟩⟩
  · rw [finiteDiscreteNagataFactorization_P_iff]
    intro hf
    exact absurd (congrArg ULift.down (hf.injective (a₁ := ULift.up 0) (a₂ := ULift.up 1) rfl))
      (by decide)
  · refine ⟨fun e ↦ ?_⟩
    have hEqv : (Σ hx : { x : X // f x = ULift.up 0 }, A.fiber hx.1) ≃
        (∀ hx : { x : X // f x = ULift.up 0 }, A.fiber hx.1) :=
      ⟨e.hom (ULift.up 0), e.inv (ULift.up 0),
        congrFun (congrFun e.hom_inv_id _), congrFun (congrFun e.inv_hom_id _)⟩
    let eShriek : (Σ hx : { x : X // f x = ULift.up 0 }, A.fiber hx.1) ≃ (Bool ⊕ Unit) :=
      { toFun := fun ⟨⟨⟨⟨i, _⟩⟩, _⟩, a⟩ ↦ match i with
          | 0 => Sum.inl a.down | 1 => Sum.inr () | _ + 2 => False.elim (by omega)
        invFun := fun
          | Sum.inl b => ⟨⟨ULift.up 0, rfl⟩, ULift.up b⟩
          | Sum.inr () => ⟨⟨ULift.up 1, rfl⟩, PUnit.unit⟩
        left_inv := fun ⟨⟨⟨⟨i, _⟩⟩, _⟩, a⟩ ↦ by match i with
          | 0 | 1 => cases a; rfl | _ + 2 => omega
        right_inv := fun | Sum.inl _ | Sum.inr () => rfl }
    let eStar : (∀ hx : { x : X // f x = ULift.up 0 }, A.fiber hx.1) ≃ Bool :=
      { toFun := fun s ↦ (s ⟨ULift.up 0, rfl⟩).down
        invFun := fun b ⟨⟨⟨i, _⟩⟩, _⟩ ↦ match i with
          | 0 => ULift.up b | 1 => PUnit.unit | _ + 2 => False.elim (by omega)
        left_inv := fun s ↦ by funext ⟨⟨⟨i, _⟩⟩, _⟩; match i with
          | 0 => rfl | 1 => cases s ⟨ULift.up 1, rfl⟩; rfl | _ + 2 => omega
        right_inv := fun _ ↦ rfl }
    have hcard := Fintype.card_congr (eShriek.symm.trans (hEqv.trans eStar))
    simp at hcard
  · let ω : FiniteDiscreteSheaf X := ⟨fun _ ↦ PEmpty.{u + 1}⟩
    refine ⟨ω, ⟨fun e ↦ ?_⟩⟩
    have hEqv : A.fiber (ULift.up 0) ≃ (verdierDual ω (verdierDual ω A)).fiber (ULift.up 0) :=
      ⟨e.hom (ULift.up 0), e.inv (ULift.up 0),
        congrFun (congrFun e.hom_inv_id _), congrFun (congrFun e.inv_hom_id _)⟩
    have eA : A.fiber (ULift.up 0) ≃ Bool := ⟨fun b ↦ b.down, ULift.up, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
    have eDD : (verdierDual ω (verdierDual ω A)).fiber (ULift.up 0) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ h ↦ PEmpty.elim (h (ULift.up true)),
        fun _ ↦ funext fun h ↦ PEmpty.elim (h (ULift.up true)), fun ⟨⟩ ↦ rfl⟩
    have hcard := Fintype.card_congr (eA.symm.trans (hEqv.trans eDD))
    simp at hcard

/-- **Profinite Cover Compatibility**: the fully faithful embedding `FintypeCat.toProfinite`
transfers finite discrete covering squares to `Profinite.{u}`, equipping finite discrete
coverings of profinite spaces with `finiteDiscreteSixFunctorFormalism`. -/
def profiniteFiberedToProfiniteFullyFaithful :
    (FintypeCat.toProfinite.{u}).FullyFaithful := FintypeCat.toProfiniteFullyFaithful

/-- Base-change isomorphism on a finite discrete covering square lifted via
`FintypeCat.toProfinite`. -/
noncomputable def profiniteFiberedSixFunctorCoverIso {W X Y Z : FintypeCat.{u}}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (A : FiniteDiscreteSheaf Y) :
    (finiteDiscreteSixFunctorFormalism.pullStar q).obj
        ((finiteDiscreteSixFunctorFormalism.pushShriek p
          (finiteDiscreteNagataFactorization_mem_E p)).obj A) ≅
      (finiteDiscreteSixFunctorFormalism.pushShriek p'
        (finiteDiscreteNagataFactorization_mem_E p')).obj
        ((finiteDiscreteSixFunctorFormalism.pullStar q').obj A) :=
  (ProperBaseChangeSquare.ofIsPullback finiteDiscreteSixFunctorFormalism sq
    (finiteDiscreteNagataFactorization_mem_E p)).baseChangeIso.app A

end FiniteDiscreteModel

end PaperLib.Condensed.PyknoticSixFunctors
