/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.SixFunctors.ProperBaseChange.SixFunctorDuality

import Mathlib.CategoryTheory.Adjunction.Unique
import TauCeti.CategoryTheory.Adjunction.Mates
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Three-to-Six Functor Promotion, Base-Change Projection Algebra, and Dualizing Twists

This module formalizes symmetric monoidal three-functor to six-functor promotion over a Nagata
factorization setup $(\mathcal{S}, E, I, P)$, extending
`PaperLib.Condensed.PyknoticSixFunctors.NagataFactorization` and bridging cleanly to
`PaperLib.Condensed.PyknoticSixFunctors.SixFunctorFormalism`.

## Main definitions

* `PaperLib.Condensed.SixFunctors.ThreeFunctorSixFunctorPkg`: packages the geometric three-functor
  data $(f^*, f_!, \otimes)$ with strong symmetric monoidal pullbacks, right-adjoint existence for
  $f^*$ and $f_!$, proper/open adjunctions ($f^* \dashv f_!$ on $P$, $j_! \dashv j^*$ on $I$),
  pasted Cartesian base-change isomorphisms, and the left projection formula.
* `PaperLib.Condensed.SixFunctors.ThreeFunctorSixFunctorPkg.pushStar`,
  `PaperLib.Condensed.SixFunctors.ThreeFunctorSixFunctorPkg.pullShriek`,
  `PaperLib.Condensed.SixFunctors.ThreeFunctorSixFunctorPkg.toSixFunctorFormalism`,
  `PaperLib.Condensed.SixFunctors.ThreeFunctorSixFunctorPkg.ofSixFunctorFormalism`: derived right
  adjoints $(f_*, f^!)$, promotion to `SixFunctorFormalism`, and round-trip extraction.
* `PaperLib.Condensed.SixFunctors.mannProjectionRightIso`,
  `PaperLib.Condensed.SixFunctors.mannBaseChangeProjectionIso`,
  `PaperLib.Condensed.SixFunctors.mannKunnethShriekIso`: symmetric projection formula,
  multiplicative Beck--Chevalley base-change projection, and the Künneth shriek formula.
* `PaperLib.Condensed.SixFunctors.pullShriekIhomNatIso`,
  `PaperLib.Condensed.SixFunctors.pullShriekIhomIso`,
  `PaperLib.Condensed.SixFunctors.pullShriekIhomExtraordinaryIso`: upper-shriek internal-Hom
  formula and extraordinary base-change compatibility.
* `PaperLib.Condensed.SixFunctors.MannDualizingTwist`,
  `PaperLib.Condensed.SixFunctors.IsInvertibleTwist`,
  `PaperLib.Condensed.SixFunctors.IsMannCohomologicallySmooth`: invertible dualizing twists
  $\omega_f = f^! \mathbf{1}_Y$ and cohomological smoothness.
* `PaperLib.Condensed.SixFunctors.finiteDiscreteThreeFunctorPkg`: concrete non-degenerate
  three-functor package on `FiniteDiscreteSheaf` over `FintypeCat`.

## Main results

* `PaperLib.Condensed.SixFunctors.pullShriekIhom_natural_left`,
  `PaperLib.Condensed.SixFunctors.pullShriekIhom_natural_right`,
  `PaperLib.Condensed.SixFunctors.pullShriekIhom_comp_eq`: two-variable naturality and exact
  composition coherence for `pullShriekIhomIso`.
* `PaperLib.Condensed.SixFunctors.properLowerShriek_baseChange_projectionFormula`: combined
  multiplicative Beck--Chevalley, right projection, Verdier duality, upper-shriek internal-Hom, and
  extraordinary base-change package.
* `PaperLib.Condensed.SixFunctors.isMannCohomologicallySmoothOpen`,
  `PaperLib.Condensed.SixFunctors.isMannCohomologicallySmoothId`,
  `PaperLib.Condensed.SixFunctors.isMannCohomologicallySmoothIso`,
  `PaperLib.Condensed.SixFunctors.mannTwistCompIso`,
  `PaperLib.Condensed.SixFunctors.isMannCohomologicallySmoothComp`,
  `PaperLib.Condensed.SixFunctors.mannSmoothTwistHomIso`,
  `PaperLib.Condensed.SixFunctors.mannSmoothPullStarIhomIso`,
  `PaperLib.Condensed.SixFunctors.mannTwistBaseChangeIso`: stability of cohomological smoothness,
  multiplicativity $\omega_{f \gg g} \cong \omega_f \otimes f^* \omega_g$, twist-Hom formulas, and
  base change of dualizing twists.
* `PaperLib.Condensed.SixFunctors.cohomologicallySmooth_upperShriek_twistWitness`: concrete
  instantiation on `FiniteDiscreteSheaf` over `FintypeCat`.

## References

* [B. Conrad, *Grothendieck duality and base change*][conrad2000] (2000), Lecture Notes in
  Mathematics 1750, Ch. 3–4, doi:10.1007/b75857, ISBN 3-540-41134-8, MR1804902.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Grundlehren der
  mathematischen Wissenschaften 332, Ch. 1, 17–18, doi:10.1007/3-540-27950-4.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 4, ISBN
  048680903X.

## Tags

six-functor formalism, Nagata factorization, base change, projection formula, Verdier duality,
cohomological smoothness, dualizing twist
-/

public section

universe v₁ u₁ v₂ u₂ u

namespace PaperLib.Condensed.SixFunctors

open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory Limits
open PaperLib.Condensed.PyknoticSixFunctors

/-! ### Private Adjunction-Uniqueness Helpers -/

private lemma rightAdjointUniq_homEquiv_symm {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L ⊣ R₁) (adj₂ : L ⊣ R₂)
    (A : C) (B : D) (g : A ⟶ R₁.obj B) :
    (adj₂.homEquiv A B).symm (g ≫ (Adjunction.rightAdjointUniq adj₁ adj₂).hom.app B) =
      (adj₁.homEquiv A B).symm g := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.rightAdjointUniq_hom_app_counit]

/-! ### 1. Three-Functor to Six-Functor Package -/

/-- **Three-Functor to Six-Functor Package**: packages the symmetric monoidal geometric
three-functor data $(f^*, f_!, \otimes)$ over a Nagata factorization setup
$(\mathcal{S}, E, I, P)$, together with right-adjoint existence for $f^*$ and $f_!$, proper and
open adjunction compatibilities ($f^* \dashv f_!$ on $P$, $j_! \dashv j^*$ on $I$), pasted
Cartesian base-change isomorphisms, and the left projection formula. All six-functor operations
$(f_*, f^!)$ and their coherences are derived by uniqueness of right adjoints. -/
structure ThreeFunctorSixFunctorPkg (𝒮 : Type u₁) [Category.{v₁} 𝒮]
    (G : NagataFactorization 𝒮) (D : 𝒮 → Type u₂) [∀ X, Category.{v₂} (D X)]
    [∀ X, MonoidalCategory.{v₂} (D X)] [∀ X, SymmetricCategory (D X)]
    [∀ X, MonoidalClosed (D X)] where
  /-- Pullback functor $f^* : D(Y) \to D(X)$. -/
  pullStar : ∀ {X Y : 𝒮}, (X ⟶ Y) → (D Y ⥤ D X)
  /-- Strong symmetric monoidal structure on $f^*$. -/
  pullStarBraided : ∀ {X Y : 𝒮} (f : X ⟶ Y), (pullStar f).Braided
  /-- Identity coherence $(\mathrm{id}_X)^* \cong \mathrm{id}_{D(X)}$. -/
  pullStarId : ∀ (X : 𝒮), pullStar (𝟙 X) ≅ 𝟭 (D X)
  /-- Composition coherence $(f \gg g)^* \cong f^* \circ g^*$. -/
  pullStarComp : ∀ {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z),
    pullStar (f ≫ g) ≅ pullStar g ⋙ pullStar f
  /-- Existence of a right adjoint $f_*$ to $f^*$. -/
  pullStarIsLeftAdjoint : ∀ {X Y : 𝒮} (f : X ⟶ Y), (pullStar f).IsLeftAdjoint
  /-- Compactly supported / lower-shriek pushforward $f_! : D(X) \to D(Y)$ for $f \in E$. -/
  pushShriek : ∀ {X Y : 𝒮} (f : X ⟶ Y), G.E f → (D X ⥤ D Y)
  /-- Identity coherence $(\mathrm{id}_X)_! \cong \mathrm{id}_{D(X)}$. -/
  pushShriekId : ∀ (X : 𝒮), pushShriek (𝟙 X) (G.id_mem_E X) ≅ 𝟭 (D X)
  /-- Composition coherence $(f \gg g)_! \cong g_! \circ f_!$. -/
  pushShriekComp : ∀ {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : G.E f) (hg : G.E g),
    pushShriek (f ≫ g) (G.comp_mem_E hf hg) ≅ pushShriek f hf ⋙ pushShriek g hg
  /-- Existence of a right adjoint $f^!$ to $f_!$ for $f \in E$. -/
  pushShriekIsLeftAdjoint : ∀ {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f), (pushShriek f hf).IsLeftAdjoint
  /-- Proper morphism adjunction $p^* \dashv p_!$ for $p \in P$, yielding $p_! \cong p_*$. -/
  properAdj : ∀ {X Y : 𝒮} {p : X ⟶ Y} (hp : G.P p),
    pullStar p ⊣ pushShriek p (G.mem_E_of_P hp)
  /-- Open immersion adjunction $j_! \dashv j^*$ for $j \in I$, yielding $j^! \cong j^*$. -/
  openAdj : ∀ {X Y : 𝒮} {j : X ⟶ Y} (hj : G.I j),
    pushShriek j (G.mem_E_of_I hj) ⊣ pullStar j
  /-- Cartesian base-change isomorphism $q^* \circ p_! \cong p'_! \circ q'^*$. -/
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

namespace ThreeFunctorSixFunctorPkg

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮} {D : 𝒮 → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
  [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)]
  (P : ThreeFunctorSixFunctorPkg 𝒮 G D)

/-- Braided monoidal functor instance for $f^*$. -/
scoped instance instPullStarBraided {X Y : 𝒮} (f : X ⟶ Y) : (P.pullStar f).Braided :=
  P.pullStarBraided f

/-- Strong monoidal functor instance for $f^*$. -/
scoped instance instPullStarMonoidal {X Y : 𝒮} (f : X ⟶ Y) : (P.pullStar f).Monoidal :=
  (P.pullStarBraided f).toMonoidal

/-- Left-adjoint instance for $f^*$. -/
scoped instance instPullStarIsLeftAdjoint {X Y : 𝒮} (f : X ⟶ Y) : (P.pullStar f).IsLeftAdjoint :=
  P.pullStarIsLeftAdjoint f

/-- Left-adjoint instance for $f_!$. -/
scoped instance instPushShriekIsLeftAdjoint {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    (P.pushShriek f hf).IsLeftAdjoint :=
  P.pushShriekIsLeftAdjoint f hf

/-- Strong monoidal tensor comparison isomorphism $f^*(A \otimes B) \cong f^* A \otimes f^* B$. -/
def pullStarTensorIso {X Y : 𝒮} (f : X ⟶ Y) (A B : D Y) :
    (P.pullStar f).obj (A ⊗ B) ≅ (P.pullStar f).obj A ⊗ (P.pullStar f).obj B :=
  (Functor.Monoidal.μIso (P.pullStar f) A B).symm

/-- Strong monoidal unit comparison isomorphism $f^*(\mathbf{1}_Y) \cong \mathbf{1}_X$. -/
def pullStarUnitIso {X Y : 𝒮} (f : X ⟶ Y) : (P.pullStar f).obj (𝟙_ (D Y)) ≅ 𝟙_ (D X) :=
  (Functor.Monoidal.εIso (P.pullStar f)).symm

/-- Derived ordinary pushforward $f_* : D(X) \to D(Y)$ as the chosen right adjoint of $f^*$. -/
@[expose] noncomputable def pushStar {X Y : 𝒮} (f : X ⟶ Y) : D X ⥤ D Y :=
  (P.pullStar f).rightAdjoint

/-- Definitional equation for `pushStar`. -/
theorem pushStar_def {X Y : 𝒮} (f : X ⟶ Y) :
    P.pushStar f =
      (let _ := P.pullStarIsLeftAdjoint f; (P.pullStar f).rightAdjoint) :=
  rfl

/-- Derived adjunction $f^* \dashv f_*$. -/
@[expose] noncomputable def starAdj {X Y : 𝒮} (f : X ⟶ Y) : P.pullStar f ⊣ P.pushStar f :=
  Adjunction.ofIsLeftAdjoint (P.pullStar f)

/-- Definitional equation for `starAdj`. -/
theorem starAdj_def {X Y : 𝒮} (f : X ⟶ Y) :
    P.starAdj f =
      (let _ := P.pullStarIsLeftAdjoint f; Adjunction.ofIsLeftAdjoint (P.pullStar f)) :=
  rfl

/-- Derived exceptional pullback $f^! : D(Y) \to D(X)$ as the chosen right adjoint of $f_!$. -/
@[expose] noncomputable def pullShriek {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) : D Y ⥤ D X :=
  (P.pushShriek f hf).rightAdjoint

/-- Definitional equation for `pullShriek`. -/
theorem pullShriek_def {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    P.pullShriek f hf =
      (let _ := P.pushShriekIsLeftAdjoint f hf; (P.pushShriek f hf).rightAdjoint) :=
  rfl

/-- Derived adjunction $f_! \dashv f^!$ for $f \in E$. -/
@[expose] noncomputable def shriekAdj {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    P.pushShriek f hf ⊣ P.pullShriek f hf :=
  Adjunction.ofIsLeftAdjoint (P.pushShriek f hf)

/-- Definitional equation for `shriekAdj`. -/
theorem shriekAdj_def {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    P.shriekAdj f hf =
      (let _ := P.pushShriekIsLeftAdjoint f hf; Adjunction.ofIsLeftAdjoint (P.pushShriek f hf)) :=
  rfl

/-- Derived identity coherence $(\mathrm{id}_X)_* \cong \mathrm{id}_{D(X)}$. -/
noncomputable def pushStarId (X : 𝒮) : P.pushStar (𝟙 X) ≅ 𝟭 (D X) :=
  Adjunction.rightAdjointUniq ((P.starAdj (𝟙 X)).ofNatIsoLeft (P.pullStarId X)) Adjunction.id

/-- Derived composition coherence $(f \gg g)_* \cong g_* \circ f_*$. -/
noncomputable def pushStarComp {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.pushStar (f ≫ g) ≅ P.pushStar f ⋙ P.pushStar g :=
  Adjunction.rightAdjointUniq ((P.starAdj (f ≫ g)).ofNatIsoLeft (P.pullStarComp f g))
    ((P.starAdj g).comp (P.starAdj f))

/-- Derived identity coherence $(\mathrm{id}_X)^! \cong \mathrm{id}_{D(X)}$. -/
noncomputable def pullShriekId (X : 𝒮) : P.pullShriek (𝟙 X) (G.id_mem_E X) ≅ 𝟭 (D X) :=
  Adjunction.rightAdjointUniq
    ((P.shriekAdj (𝟙 X) (G.id_mem_E X)).ofNatIsoLeft (P.pushShriekId X)) Adjunction.id

/-- Derived composition coherence $(f \gg g)^! \cong f^! \circ g^!$. -/
noncomputable def pullShriekComp {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : G.E f) (hg : G.E g) :
    P.pullShriek (f ≫ g) (G.comp_mem_E hf hg) ≅ P.pullShriek g hg ⋙ P.pullShriek f hf :=
  Adjunction.rightAdjointUniq
    ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).ofNatIsoLeft (P.pushShriekComp hf hg))
    ((P.shriekAdj f hf).comp (P.shriekAdj g hg))

/-- Derived proper compatibility $p_! \cong p_*$ for $p \in P$, obtained by uniqueness of right
adjoints from `properAdj` ($p^* \dashv p_!$) and `starAdj` ($p^* \dashv p_*$). -/
noncomputable def properShriekIso {X Y : 𝒮} {p : X ⟶ Y} (hp : G.P p) :
    P.pushShriek p (G.mem_E_of_P hp) ≅ P.pushStar p :=
  Adjunction.rightAdjointUniq (P.properAdj hp) (P.starAdj p)

/-- Derived open immersion compatibility $j^! \cong j^*$ for $j \in I$, obtained by uniqueness of
right adjoints from `shriekAdj` ($j_! \dashv j^!$) and `openAdj` ($j_! \dashv j^*$). -/
noncomputable def openPullShriekIso {X Y : 𝒮} {j : X ⟶ Y} (hj : G.I j) :
    P.pullShriek j (G.mem_E_of_I hj) ≅ P.pullStar j :=
  Adjunction.rightAdjointUniq (P.shriekAdj j (G.mem_E_of_I hj)) (P.openAdj hj)

/-- Naturality of `properShriekIso` on morphisms in $D(X)$. -/
@[reassoc]
theorem properShriekIso_hom_naturality {X Y : 𝒮} {p : X ⟶ Y} (hp : G.P p)
    {A₁ A₂ : D X} (u : A₁ ⟶ A₂) :
    (P.pushShriek p (G.mem_E_of_P hp)).map u ≫ (P.properShriekIso hp).hom.app A₂ =
      (P.properShriekIso hp).hom.app A₁ ≫ (P.pushStar p).map u :=
  (P.properShriekIso hp).hom.naturality u

/-- Naturality of `openPullShriekIso` on morphisms in $D(Y)$. -/
@[reassoc]
theorem openPullShriekIso_hom_naturality {X Y : 𝒮} {j : X ⟶ Y} (hj : G.I j)
    {B₁ B₂ : D Y} (v : B₁ ⟶ B₂) :
    (P.pullShriek j (G.mem_E_of_I hj)).map v ≫ (P.openPullShriekIso hj).hom.app B₂ =
      (P.openPullShriekIso hj).hom.app B₁ ≫ (P.pullStar j).map v :=
  (P.openPullShriekIso hj).hom.naturality v

/-- Adjunction characterization of `properShriekIso` on hom-sets. -/
@[reassoc]
theorem properShriekIso_homEquiv {X Y : 𝒮} {p : X ⟶ Y} (hp : G.P p)
    (B : D Y) (A : D X) (φ : (P.pullStar p).obj B ⟶ A) :
    (P.properAdj hp).homEquiv B A φ ≫ (P.properShriekIso hp).hom.app A =
      (P.starAdj p).homEquiv B A φ := by
  simpa [properShriekIso, Adjunction.rightAdjointUniq] using
    Adjunction.homEquiv_conjugateEquiv (P.properAdj hp) (P.starAdj p) (𝟙 _) φ

/-- Adjunction characterization of `openPullShriekIso` on hom-sets. -/
@[reassoc]
theorem openPullShriekIso_homEquiv {X Y : 𝒮} {j : X ⟶ Y} (hj : G.I j)
    (A : D X) (B : D Y) (φ : (P.pushShriek j (G.mem_E_of_I hj)).obj A ⟶ B) :
    (P.shriekAdj j (G.mem_E_of_I hj)).homEquiv A B φ ≫ (P.openPullShriekIso hj).hom.app B =
      (P.openAdj hj).homEquiv A B φ := by
  simpa [openPullShriekIso, Adjunction.rightAdjointUniq] using
    Adjunction.homEquiv_conjugateEquiv (P.shriekAdj j (G.mem_E_of_I hj)) (P.openAdj hj) (𝟙 _) φ

/-- Adjunction characterization of `pullShriekComp` on hom-sets. -/
@[reassoc]
theorem pullShriekComp_homEquiv {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : G.E f) (hg : G.E g) (A : D X) (C : D Z)
    (φ : (P.pushShriek g hg).obj ((P.pushShriek f hf).obj A) ⟶ C) :
    (P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).homEquiv A C
        ((P.pushShriekComp hf hg).hom.app A ≫ φ) ≫
        (P.pullShriekComp hf hg).hom.app C =
      (P.shriekAdj f hf).homEquiv A ((P.pullShriek g hg).obj C)
        ((P.shriekAdj g hg).homEquiv ((P.pushShriek f hf).obj A) C φ) := by
  have h := Adjunction.homEquiv_conjugateEquiv
    ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).ofNatIsoLeft (P.pushShriekComp hf hg))
    ((P.shriekAdj f hf).comp (P.shriekAdj g hg)) (𝟙 _) φ
  simpa [pullShriekComp, Adjunction.rightAdjointUniq, Adjunction.comp_homEquiv,
    Adjunction.ofNatIsoLeft, Adjunction.homEquiv_unit] using h

/-- **Three-to-Six Functor Promotion**: every `ThreeFunctorSixFunctorPkg` canonically
promotes to a full `SixFunctorFormalism`. -/
@[expose] noncomputable def toSixFunctorFormalism : SixFunctorFormalism 𝒮 G D where
  pullStar := P.pullStar
  pullStarBraided := P.pullStarBraided
  pushStar := P.pushStar
  starAdj := P.starAdj
  pullStarId := P.pullStarId
  pullStarComp := P.pullStarComp
  pushStarId := P.pushStarId
  pushStarComp := P.pushStarComp
  pushShriek := P.pushShriek
  pullShriek := P.pullShriek
  shriekAdj := P.shriekAdj
  pushShriekId := P.pushShriekId
  pushShriekComp := P.pushShriekComp
  pullShriekId := P.pullShriekId
  pullShriekComp := P.pullShriekComp
  properShriekIso := P.properShriekIso
  openPullShriekIso := P.openPullShriekIso
  baseChangeIso := P.baseChangeIso
  baseChangeIso_paste_horiz := P.baseChangeIso_paste_horiz
  baseChangeIso_paste_vert := P.baseChangeIso_paste_vert
  projFormulaLeftNatIso := P.projFormulaLeftNatIso
  projFormulaLeft_natural := P.projFormulaLeft_natural

/-- `P.toSixFunctorFormalism.pullStar` agrees definitionally with `P.pullStar`. -/
@[simp] theorem toSixFunctorFormalism_pullStar {X Y : 𝒮} (f : X ⟶ Y) :
    P.toSixFunctorFormalism.pullStar f = P.pullStar f := rfl

/-- `P.toSixFunctorFormalism.pushStar` agrees definitionally with `P.pushStar`. -/
@[simp] theorem toSixFunctorFormalism_pushStar {X Y : 𝒮} (f : X ⟶ Y) :
    P.toSixFunctorFormalism.pushStar f = P.pushStar f := rfl

/-- `P.toSixFunctorFormalism.pushShriek` agrees definitionally with `P.pushShriek`. -/
@[simp] theorem toSixFunctorFormalism_pushShriek {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    P.toSixFunctorFormalism.pushShriek f hf = P.pushShriek f hf := rfl

/-- `P.toSixFunctorFormalism.pullShriek` agrees definitionally with `P.pullShriek`. -/
@[simp] theorem toSixFunctorFormalism_pullShriek {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    P.toSixFunctorFormalism.pullShriek f hf = P.pullShriek f hf := rfl

/-- `P.toSixFunctorFormalism.starAdj` agrees definitionally with `P.starAdj`. -/
@[simp] theorem toSixFunctorFormalism_starAdj {X Y : 𝒮} (f : X ⟶ Y) :
    P.toSixFunctorFormalism.starAdj f = P.starAdj f := rfl

/-- `P.toSixFunctorFormalism.shriekAdj` agrees definitionally with `P.shriekAdj`. -/
@[simp] theorem toSixFunctorFormalism_shriekAdj {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    P.toSixFunctorFormalism.shriekAdj f hf = P.shriekAdj f hf := rfl

/-- `P.toSixFunctorFormalism.baseChangeIso` agrees definitionally with `P.baseChangeIso`. -/
@[simp] theorem toSixFunctorFormalism_baseChangeIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) (hp' : G.E p') :
    P.toSixFunctorFormalism.baseChangeIso sq hp hp' = P.baseChangeIso sq hp hp' := rfl

/-- `P.toSixFunctorFormalism.projFormulaLeftNatIso` agrees definitionally with
`P.projFormulaLeftNatIso`. -/
@[simp] theorem toSixFunctorFormalism_projFormulaLeftNatIso {X Y : 𝒮} (f : X ⟶ Y)
    (hf : G.E f) (B : D Y) :
    P.toSixFunctorFormalism.projFormulaLeftNatIso f hf B = P.projFormulaLeftNatIso f hf B := rfl

/-- Extract the underlying three-functor package from any `SixFunctorFormalism`. -/
@[expose] def ofSixFunctorFormalism (F : SixFunctorFormalism 𝒮 G D) :
    ThreeFunctorSixFunctorPkg 𝒮 G D where
  pullStar := F.pullStar
  pullStarBraided := F.pullStarBraided
  pullStarId := F.pullStarId
  pullStarComp := F.pullStarComp
  pullStarIsLeftAdjoint f := (F.starAdj f).isLeftAdjoint
  pushShriek := F.pushShriek
  pushShriekId := F.pushShriekId
  pushShriekComp := F.pushShriekComp
  pushShriekIsLeftAdjoint f hf := (F.shriekAdj f hf).isLeftAdjoint
  properAdj hp := (F.starAdj _).ofNatIsoRight (F.properShriekIso hp).symm
  openAdj hj := (F.shriekAdj _ (G.mem_E_of_I hj)).ofNatIsoRight (F.openPullShriekIso hj)
  baseChangeIso := F.baseChangeIso
  baseChangeIso_paste_horiz := F.baseChangeIso_paste_horiz
  baseChangeIso_paste_vert := F.baseChangeIso_paste_vert
  projFormulaLeftNatIso := F.projFormulaLeftNatIso
  projFormulaLeft_natural := F.projFormulaLeft_natural

/-- Canonical comparison between derived `pushStar` of `ofSixFunctorFormalism F` and
`F.pushStar`. -/
noncomputable def ofSixFunctorFormalismPushStarIso (F : SixFunctorFormalism 𝒮 G D)
    {X Y : 𝒮} (f : X ⟶ Y) :
    (ofSixFunctorFormalism F).pushStar f ≅ F.pushStar f :=
  Adjunction.rightAdjointUniq ((ofSixFunctorFormalism F).starAdj f) (F.starAdj f)

/-- Canonical comparison between derived `pullShriek` of `ofSixFunctorFormalism F` and
`F.pullShriek`. -/
noncomputable def ofSixFunctorFormalismPullShriekIso (F : SixFunctorFormalism 𝒮 G D)
    {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    (ofSixFunctorFormalism F).pullShriek f hf ≅ F.pullShriek f hf :=
  Adjunction.rightAdjointUniq ((ofSixFunctorFormalism F).shriekAdj f hf) (F.shriekAdj f hf)

end ThreeFunctorSixFunctorPkg

/-! ### 2. Multiplicative Beck-Chevalley, Projection, Verdier & Upper-Shriek Internal-Hom -/

section BaseChangeProjectionVerdier

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮} {D : 𝒮 → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
  [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)]
  (P : ThreeFunctorSixFunctorPkg 𝒮 G D)

/-- Left projection formula isomorphism $f_!(f^* B \otimes A) \cong B \otimes f_! A$. -/
def mannProjectionLeftIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (B : D Y) (A : D X) :
    (P.pushShriek f hf).obj ((P.pullStar f).obj B ⊗ A) ≅ B ⊗ (P.pushShriek f hf).obj A :=
  (P.projFormulaLeftNatIso f hf B).app A

/-- Right / symmetric projection formula isomorphism
$f_!(A \otimes f^* B) \cong f_! A \otimes B$. -/
def mannProjectionRightIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) (B : D Y) :
    (P.pushShriek f hf).obj (A ⊗ (P.pullStar f).obj B) ≅ (P.pushShriek f hf).obj A ⊗ B :=
  (P.pushShriek f hf).mapIso (β_ A ((P.pullStar f).obj B)) ≪≫
    mannProjectionLeftIso P f hf B A ≪≫ β_ B ((P.pushShriek f hf).obj A)

/-- Naturality of `mannProjectionLeftIso` in the base object $B \in D(Y)$. -/
@[reassoc]
theorem mannProjectionLeft_natural_left {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    {B₁ B₂ : D Y} (u : B₁ ⟶ B₂) (A : D X) :
    (P.pushShriek f hf).map ((P.pullStar f).map u ▷ A) ≫
        (mannProjectionLeftIso P f hf B₂ A).hom =
      (mannProjectionLeftIso P f hf B₁ A).hom ≫ (u ▷ (P.pushShriek f hf).obj A) :=
  P.projFormulaLeft_natural f hf u A

/-- Naturality of `mannProjectionLeftIso` in the source object $A \in D(X)$. -/
@[reassoc]
theorem mannProjectionLeft_natural_right {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (B : D Y) {A₁ A₂ : D X} (v : A₁ ⟶ A₂) :
    (P.pushShriek f hf).map ((P.pullStar f).obj B ◁ v) ≫
        (mannProjectionLeftIso P f hf B A₂).hom =
      (mannProjectionLeftIso P f hf B A₁).hom ≫ (B ◁ (P.pushShriek f hf).map v) :=
  (P.projFormulaLeftNatIso f hf B).hom.naturality v

/-- Naturality of `mannProjectionRightIso` in the source object $A \in D(X)$. -/
@[reassoc]
theorem mannProjectionRight_natural_left {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    {A₁ A₂ : D X} (u : A₁ ⟶ A₂) (B : D Y) :
    (P.pushShriek f hf).map (u ▷ (P.pullStar f).obj B) ≫
        (mannProjectionRightIso P f hf A₂ B).hom =
      (mannProjectionRightIso P f hf A₁ B).hom ≫ ((P.pushShriek f hf).map u ▷ B) := by
  dsimp [mannProjectionRightIso, mannProjectionLeftIso]
  rw [← Category.assoc, ← Functor.map_comp, braiding_naturality_left, Functor.map_comp,
    Category.assoc]
  have hnat := mannProjectionLeft_natural_right P f hf B u
  dsimp [mannProjectionLeftIso] at hnat
  rw [reassoc_of% hnat, braiding_naturality_right]
  simp only [Category.assoc]

/-- Naturality of `mannProjectionRightIso` in the base object $B \in D(Y)$. -/
@[reassoc]
theorem mannProjectionRight_natural_right {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (A : D X) {B₁ B₂ : D Y} (v : B₁ ⟶ B₂) :
    (P.pushShriek f hf).map (A ◁ (P.pullStar f).map v) ≫
        (mannProjectionRightIso P f hf A B₂).hom =
      (mannProjectionRightIso P f hf A B₁).hom ≫ ((P.pushShriek f hf).obj A ◁ v) := by
  dsimp [mannProjectionRightIso, mannProjectionLeftIso]
  rw [← Category.assoc, ← Functor.map_comp, braiding_naturality_right, Functor.map_comp,
    Category.assoc, reassoc_of% (P.projFormulaLeft_natural f hf v A), braiding_naturality_left]
  simp only [Category.assoc]

/-- Functorial right projection formula $f_!(A \otimes f^*(-)) \cong f_! A \otimes (-)$. -/
def mannProjectionRightNatIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) :
    P.pullStar f ⋙ tensorLeft A ⋙ P.pushShriek f hf ≅
      tensorLeft ((P.pushShriek f hf).obj A) :=
  NatIso.ofComponents (fun B ↦ mannProjectionRightIso P f hf A B)
    (fun v ↦ mannProjectionRight_natural_right P f hf A v)

/-- Objectwise Beck--Chevalley base-change isomorphism
$q^*(p_! A) \cong p'_!(q'^* A)$ along a Cartesian square. -/
def mannBaseChangeIso {W X Y Z : 𝒮} {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) (A : D Y) :
    (P.pullStar q).obj ((P.pushShriek p hp).obj A) ≅
      (P.pushShriek p' (G.baseChange_E sq hp)).obj ((P.pullStar q').obj A) :=
  (P.baseChangeIso sq hp (G.baseChange_E sq hp)).app A

/-- Commutative-square pullback coherence $p'^*(q^* B) \cong q'^*(p^* B)$ from
$p' \gg q = q' \gg p$. -/
def mannPullStarSquareIso {W X Y Z : 𝒮} {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (hcomm : p' ≫ q = q' ≫ p) (B : D Z) :
    (P.pullStar p').obj ((P.pullStar q).obj B) ≅ (P.pullStar q').obj ((P.pullStar p).obj B) :=
  ((P.pullStarComp p' q).app B).symm ≪≫
    (eqToIso (congrArg (fun k ↦ (P.pullStar k).obj B) hcomm)) ≪≫ (P.pullStarComp q' p).app B

/-- **Multiplicative Beck--Chevalley Projection Isomorphism** along a Cartesian square:
$$q^*(p_!(A \otimes p^* B)) \cong p'_!(q'^* A) \otimes q^* B.$$ -/
def mannBaseChangeProjectionIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) (A : D Y) (B : D Z) :
    (P.pullStar q).obj ((P.pushShriek p hp).obj (A ⊗ (P.pullStar p).obj B)) ≅
      (P.pushShriek p' (G.baseChange_E sq hp)).obj ((P.pullStar q').obj A) ⊗
        (P.pullStar q).obj B :=
  (P.pullStar q).mapIso (mannProjectionRightIso P p hp A B) ≪≫
    P.pullStarTensorIso q ((P.pushShriek p hp).obj A) B ≪≫
    whiskerRightIso (mannBaseChangeIso P sq hp A) ((P.pullStar q).obj B)

/-- Alternative base-change-then-projection path for the Cartesian square:
$$q^*(p_!(A \otimes p^* B)) \cong p'_!(q'^* A) \otimes q^* B$$
obtained by applying base change first, strong monoidality of $q'^*$, square coherence, and the
projection formula for $p'$. -/
def mannBaseChangeThenProjectionIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) (A : D Y) (B : D Z) :
    (P.pullStar q).obj ((P.pushShriek p hp).obj (A ⊗ (P.pullStar p).obj B)) ≅
      (P.pushShriek p' (G.baseChange_E sq hp)).obj ((P.pullStar q').obj A) ⊗
        (P.pullStar q).obj B :=
  mannBaseChangeIso P sq hp (A ⊗ (P.pullStar p).obj B) ≪≫
    (P.pushShriek p' (G.baseChange_E sq hp)).mapIso
      (P.pullStarTensorIso q' A ((P.pullStar p).obj B)) ≪≫
    (P.pushShriek p' (G.baseChange_E sq hp)).mapIso
      (whiskerLeftIso ((P.pullStar q').obj A) (mannPullStarSquareIso P sq.w B).symm) ≪≫
    mannProjectionRightIso P p' (G.baseChange_E sq hp) ((P.pullStar q').obj A)
      ((P.pullStar q).obj B)

/-- **Künneth Shriek Formula** for a fiber product square `sq : IsPullback p' q' q p` with
$p, q \in E$:
$$p_! A \otimes q_! B \cong (p' \gg q)_!(q'^* A \otimes p'^* B),$$
derived from the left projection formula, Cartesian base change, right projection formula, and
shriek composition. -/
def mannKunnethShriekIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) (hq : G.E q) (A : D Y) (B : D X) :
    (P.pushShriek p hp).obj A ⊗ (P.pushShriek q hq).obj B ≅
      (P.pushShriek (p' ≫ q) (G.comp_mem_E (G.baseChange_E sq hp) hq)).obj
        ((P.pullStar q').obj A ⊗ (P.pullStar p').obj B) :=
  (mannProjectionLeftIso P q hq ((P.pushShriek p hp).obj A) B).symm ≪≫
    (P.pushShriek q hq).mapIso (whiskerRightIso (mannBaseChangeIso P sq hp A) B) ≪≫
    (P.pushShriek q hq).mapIso
      (mannProjectionRightIso P p' (G.baseChange_E sq hp) ((P.pullStar q').obj A) B).symm ≪≫
    ((P.pushShriekComp (G.baseChange_E sq hp) hq).app
      ((P.pullStar q').obj A ⊗ (P.pullStar p').obj B)).symm

/-- **Verdier Hom-Set Adjunction** $\mathrm{Hom}(f_! A, B) \simeq \mathrm{Hom}(A, f^! B)$. -/
noncomputable def mannVerdierHomEquiv {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) (B : D Y) :
    ((P.pushShriek f hf).obj A ⟶ B) ≃ (A ⟶ (P.pullShriek f hf).obj B) :=
  (P.shriekAdj f hf).homEquiv A B

/-- **Local Verdier Internal-Hom Adjunction** (functorial):
$f_* \underline{\mathrm{Hom}}_X(A, f^!(-)) \cong \underline{\mathrm{Hom}}_Y(f_! A, -)$. -/
noncomputable def mannLocalVerdierNatIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) :
    P.pullShriek f hf ⋙ ihom A ⋙ P.pushStar f ≅ ihom ((P.pushShriek f hf).obj A) :=
  localVerdierDualityNatIso P.toSixFunctorFormalism f hf A

/-- **Local Verdier Internal-Hom Adjunction** (objectwise):
$f_* \underline{\mathrm{Hom}}_X(A, f^! B) \cong \underline{\mathrm{Hom}}_Y(f_! A, B)$. -/
noncomputable def mannLocalVerdierIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (A : D X) (B : D Y) :
    (P.pushStar f).obj ((ihom A).obj ((P.pullShriek f hf).obj B)) ≅
      (ihom ((P.pushShriek f hf).obj A)).obj B :=
  (mannLocalVerdierNatIso P f hf A).app B

/-- Classical push-pull internal-Hom isomorphism
$f_* \underline{\mathrm{Hom}}_X(f^* B, A) \cong \underline{\mathrm{Hom}}_Y(B, f_* A)$. -/
noncomputable def mannPushStarIhomPullStarIso {X Y : 𝒮} (f : X ⟶ Y) (B : D Y) (A : D X) :
    (P.pushStar f).obj ((ihom ((P.pullStar f).obj B)).obj A) ≅
      (ihom B).obj ((P.pushStar f).obj A) :=
  pushStarIhomPullStarIso P.toSixFunctorFormalism f B A

/-- Extraordinary base-change natural isomorphism $p^! \circ q_* \cong q'_* \circ p'^!$. -/
noncomputable def mannExtraordinaryBaseChangeNatIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) :
    P.pushStar q ⋙ P.pullShriek p hp ≅
      P.pullShriek p' (G.baseChange_E sq hp) ⋙ P.pushStar q' :=
  properBaseChangeExtraordinaryNatIso P.toSixFunctorFormalism
    (ProperBaseChangeSquare.ofIsPullback P.toSixFunctorFormalism sq hp)

/-- Objectwise extraordinary base-change isomorphism $p^!(q_* E) \cong q'_*(p'^! E)$. -/
noncomputable def mannExtraordinaryBaseChangeIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) (E : D X) :
    (P.pullShriek p hp).obj ((P.pushStar q).obj E) ≅
      (P.pushStar q').obj ((P.pullShriek p' (G.baseChange_E sq hp)).obj E) :=
  (mannExtraordinaryBaseChangeNatIso P sq hp).app E

/-- **Upper-Shriek Internal-Hom Natural Isomorphism**
$$f^! \underline{\mathrm{Hom}}_Y(B, -) \cong \underline{\mathrm{Hom}}_X(f^* B, f^!(-)),$$
proved by uniqueness of right adjoints from $f_! \dashv f^!$, tensor-Hom adjunction, and the
left projection formula $f_!(f^* B \otimes -) \cong B \otimes f_!(-)$. -/
noncomputable def pullShriekIhomNatIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (B : D Y) :
    ihom B ⋙ P.pullShriek f hf ≅ P.pullShriek f hf ⋙ ihom ((P.pullStar f).obj B) :=
  Adjunction.rightAdjointUniq
    ((P.shriekAdj f hf).comp (ihom.adjunction B))
    (((ihom.adjunction ((P.pullStar f).obj B)).comp (P.shriekAdj f hf)).ofNatIsoLeft
      (P.projFormulaLeftNatIso f hf B))

/-- **Upper-Shriek Internal-Hom Formula** (objectwise):
$$f^! \underline{\mathrm{Hom}}_Y(B, C) \cong \underline{\mathrm{Hom}}_X(f^* B, f^! C).$$ -/
noncomputable def pullShriekIhomIso {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) (B C : D Y) :
    (P.pullShriek f hf).obj ((ihom B).obj C) ≅
      (ihom ((P.pullStar f).obj B)).obj ((P.pullShriek f hf).obj C) :=
  (pullShriekIhomNatIso P f hf B).app C

/-- Explicit Yoneda test-object characterization of `pullShriekIhomIso`: for every $T \in D(X)$,
composing with `pullShriekIhomIso` matches the composite adjunction bijection through the left
projection formula. -/
theorem pullShriekIhomIso_homEquiv_symm {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (B C : D Y) (T : D X) (g : T ⟶ (P.pullShriek f hf).obj ((ihom B).obj C)) :
    (((ihom.adjunction ((P.pullStar f).obj B)).comp (P.shriekAdj f hf)).homEquiv T C).symm
        (g ≫ (pullShriekIhomIso P f hf B C).hom) =
      (P.projFormulaLeftNatIso f hf B).hom.app T ≫
        (((P.shriekAdj f hf).comp (ihom.adjunction B)).homEquiv T C).symm g := by
  have h := rightAdjointUniq_homEquiv_symm
    ((P.shriekAdj f hf).comp (ihom.adjunction B))
    (((ihom.adjunction ((P.pullStar f).obj B)).comp (P.shriekAdj f hf)).ofNatIsoLeft
      (P.projFormulaLeftNatIso f hf B)) T C g
  rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply] at h
  have h' := congrArg ((P.projFormulaLeftNatIso f hf B).hom.app T ≫ ·) h
  simpa [pullShriekIhomIso, pullShriekIhomNatIso, ← Category.assoc] using h'

/-- Covariant naturality of `pullShriekIhomIso` in $C \in D(Y)$. -/
@[reassoc]
theorem pullShriekIhom_natural_right {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    (B : D Y) {C₁ C₂ : D Y} (v : C₁ ⟶ C₂) :
    (P.pullShriek f hf).map ((ihom B).map v) ≫ (pullShriekIhomIso P f hf B C₂).hom =
      (pullShriekIhomIso P f hf B C₁).hom ≫
        (ihom ((P.pullStar f).obj B)).map ((P.pullShriek f hf).map v) :=
  (pullShriekIhomNatIso P f hf B).hom.naturality v

/-- Contravariant naturality of `pullShriekIhomIso` in $B \in D(Y)$. -/
@[reassoc]
theorem pullShriekIhom_natural_left {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f)
    {B₁ B₂ : D Y} (u : B₁ ⟶ B₂) (C : D Y) :
    (P.pullShriek f hf).map ((MonoidalClosed.pre u).app C) ≫
        (pullShriekIhomIso P f hf B₁ C).hom =
      (pullShriekIhomIso P f hf B₂ C).hom ≫
        (MonoidalClosed.pre ((P.pullStar f).map u)).app ((P.pullShriek f hf).obj C) := by
  let A : D X := (P.pullShriek f hf).obj ((ihom B₂).obj C)
  let adj₁₁ := (P.shriekAdj f hf).comp (ihom.adjunction B₁)
  let adj₁₂ := (P.shriekAdj f hf).comp (ihom.adjunction B₂)
  let adj₂₁ := (ihom.adjunction ((P.pullStar f).obj B₁)).comp (P.shriekAdj f hf)
  let adj₂₂ := (ihom.adjunction ((P.pullStar f).obj B₂)).comp (P.shriekAdj f hf)
  apply (adj₂₁.homEquiv A C).symm.injective
  rw [pullShriekIhomIso_homEquiv_symm P f hf B₁ C A
    ((P.pullShriek f hf).map ((MonoidalClosed.pre u).app C))]
  have hLHS :
      (adj₁₁.homEquiv A C).symm ((P.pullShriek f hf).map ((MonoidalClosed.pre u).app C)) =
        (u ▷ (P.pushShriek f hf).obj A) ≫ (adj₁₂.homEquiv A C).symm (𝟙 A) := by
    simp only [adj₁₁, adj₁₂, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    change MonoidalClosed.uncurry
        (((P.shriekAdj f hf).homEquiv A ((ihom B₁).obj C)).symm
          ((P.pullShriek f hf).map ((MonoidalClosed.pre u).app C))) =
      (u ▷ (P.pushShriek f hf).obj A) ≫
        MonoidalClosed.uncurry (((P.shriekAdj f hf).homEquiv A ((ihom B₂).obj C)).symm (𝟙 A))
    rw [← Category.id_comp ((P.pullShriek f hf).map ((MonoidalClosed.pre u).app C)),
      Adjunction.homEquiv_naturality_right_symm, MonoidalClosed.uncurry_pre_app]
  have hRHS :
      (adj₂₁.homEquiv A C).symm ((pullShriekIhomIso P f hf B₂ C).hom ≫
          (MonoidalClosed.pre ((P.pullStar f).map u)).app ((P.pullShriek f hf).obj C)) =
        (P.pushShriek f hf).map ((P.pullStar f).map u ▷ A) ≫
          (adj₂₂.homEquiv A C).symm (pullShriekIhomIso P f hf B₂ C).hom := by
    simp only [adj₂₁, adj₂₂, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    change ((P.shriekAdj f hf).homEquiv _ C).symm (MonoidalClosed.uncurry
        ((pullShriekIhomIso P f hf B₂ C).hom ≫
          (MonoidalClosed.pre ((P.pullStar f).map u)).app ((P.pullShriek f hf).obj C))) =
      (P.pushShriek f hf).map ((P.pullStar f).map u ▷ A) ≫
        ((P.shriekAdj f hf).homEquiv _ C).symm
          (MonoidalClosed.uncurry (pullShriekIhomIso P f hf B₂ C).hom)
    rw [MonoidalClosed.uncurry_pre_app, Adjunction.homEquiv_naturality_left_symm]
  have hB₂ := pullShriekIhomIso_homEquiv_symm P f hf B₂ C A (𝟙 A)
  rw [Category.id_comp] at hB₂
  rw [hLHS, hRHS, hB₂, ← Category.assoc, ← Category.assoc, P.projFormulaLeft_natural f hf u A]

/-- Composition compatibility isomorphism for `pullShriekIhomIso` along $X \xrightarrow{f} Y
\xrightarrow{g} Z$, factoring $(f \gg g)^! \underline{\mathrm{Hom}}(B, C) \cong
\underline{\mathrm{Hom}}((f \gg g)^* B, (f \gg g)^! C)$ through `pullShriekComp`,
`pullShriekIhomIso` for $g$ and $f$, and `pullStarComp`. -/
noncomputable def pullShriekIhomCompIso {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : G.E f) (hg : G.E g) (B C : D Z) :
    (P.pullShriek (f ≫ g) (G.comp_mem_E hf hg)).obj ((ihom B).obj C) ≅
      (ihom ((P.pullStar (f ≫ g)).obj B)).obj
        ((P.pullShriek (f ≫ g) (G.comp_mem_E hf hg)).obj C) :=
  let : IsIso (MonoidalClosed.pre ((P.pullStarComp f g).app B).hom) :=
    MonoidalClosed.pre_isIso ((P.pullStarComp f g).app B)
  (P.pullShriekComp hf hg).app ((ihom B).obj C) ≪≫
    (P.pullShriek f hf).mapIso (pullShriekIhomIso P g hg B C) ≪≫
    pullShriekIhomIso P f hf ((P.pullStar g).obj B) ((P.pullShriek g hg).obj C) ≪≫
    (asIso (MonoidalClosed.pre ((P.pullStarComp f g).app B).hom)).app
      ((P.pullShriek f hf).obj ((P.pullShriek g hg).obj C)) ≪≫
    (ihom ((P.pullStar (f ≫ g)).obj B)).mapIso ((P.pullShriekComp hf hg).app C).symm

/-- **Exact Composition Coherence of `pullShriekIhomIso`**: whenever `projFormulaLeftNatIso`
satisfies the composition pasting identity for $f \gg g$, `pullShriekIhomIso` for $f \gg g$
agrees strictly with the composite isomorphism `pullShriekIhomCompIso`. -/
theorem pullShriekIhom_comp_eq {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : G.E f) (hg : G.E g) (B C : D Z)
    (hcoh : ∀ A : D X,
      (P.pushShriekComp hf hg).hom.app ((P.pullStar (f ≫ g)).obj B ⊗ A) ≫
        (P.pushShriek g hg).map ((P.pushShriek f hf).map ((P.pullStarComp f g).hom.app B ▷ A)) ≫
        (P.pushShriek g hg).map ((P.projFormulaLeftNatIso f hf ((P.pullStar g).obj B)).hom.app A) ≫
        (P.projFormulaLeftNatIso g hg B).hom.app ((P.pushShriek f hf).obj A) =
      (P.projFormulaLeftNatIso (f ≫ g) (G.comp_mem_E hf hg) B).hom.app A ≫
        (B ◁ (P.pushShriekComp hf hg).hom.app A)) :
    (pullShriekIhomIso P (f ≫ g) (G.comp_mem_E hf hg) B C).hom =
      (pullShriekIhomCompIso P hf hg B C).hom := by
  let A : D X := (P.pullShriek (f ≫ g) (G.comp_mem_E hf hg)).obj ((ihom B).obj C)
  let adjFG := (ihom.adjunction ((P.pullStar (f ≫ g)).obj B)).comp
    (P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg))
  apply (adjFG.homEquiv A C).symm.injective
  -- Step 1: Evaluate the LHS transpose via `pullShriekIhomIso_homEquiv_symm`.
  have hL := pullShriekIhomIso_homEquiv_symm P (f ≫ g) (G.comp_mem_E hf hg) B C A (𝟙 A)
  rw [Category.id_comp] at hL
  rw [hL]
  -- Step 2: Establish adjoint-composition transport identities for `pullShriekComp`.
  have hCompInv : ∀ (T : D X) (ψ : T ⟶ (P.pullShriek f hf).obj ((P.pullShriek g hg).obj C)),
      ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).homEquiv T C).symm
          (ψ ≫ (P.pullShriekComp hf hg).inv.app C) =
        (P.pushShriekComp hf hg).hom.app T ≫
          (((P.shriekAdj f hf).comp (P.shriekAdj g hg)).homEquiv T C).symm ψ := by
    intro T ψ
    have h0 := rightAdjointUniq_homEquiv_symm
      ((P.shriekAdj f hf).comp (P.shriekAdj g hg))
      ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).ofNatIsoLeft (P.pushShriekComp hf hg)) T C ψ
    have hinv : (Adjunction.rightAdjointUniq
        ((P.shriekAdj f hf).comp (P.shriekAdj g hg))
        ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).ofNatIsoLeft
          (P.pushShriekComp hf hg))).hom.app C =
        (P.pullShriekComp hf hg).inv.app C :=
      (Adjunction.rightAdjointUniq_inv_app
        ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).ofNatIsoLeft (P.pushShriekComp hf hg))
        ((P.shriekAdj f hf).comp (P.shriekAdj g hg)) C).symm
    rw [hinv, Adjunction.homEquiv_ofNatIsoLeft_symm_apply] at h0
    have h1 := congrArg ((P.pushShriekComp hf hg).hom.app T ≫ ·) h0
    simpa [← Category.assoc] using h1
  have hCompHom :
      (((P.shriekAdj f hf).comp (P.shriekAdj g hg)).homEquiv A ((ihom B).obj C)).symm
          ((P.pullShriekComp hf hg).hom.app ((ihom B).obj C)) =
        (P.pushShriekComp hf hg).inv.app A ≫
          ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).homEquiv A ((ihom B).obj C)).symm (𝟙 A) := by
    have h0 := rightAdjointUniq_homEquiv_symm
      ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).ofNatIsoLeft (P.pushShriekComp hf hg))
      ((P.shriekAdj f hf).comp (P.shriekAdj g hg)) A ((ihom B).obj C) (𝟙 A)
    rw [Category.id_comp, Adjunction.homEquiv_ofNatIsoLeft_symm_apply] at h0
    exact h0
  -- Step 3: Unpack the RHS composite step-by-step across the adjunctions for `f` and `g`.
  let φ₁ := (P.pullShriekComp hf hg).hom.app ((ihom B).obj C) ≫
    (P.pullShriek f hf).map (pullShriekIhomIso P g hg B C).hom
  let φ₂ := φ₁ ≫ (pullShriekIhomIso P f hf ((P.pullStar g).obj B) ((P.pullShriek g hg).obj C)).hom
  have hStep1 :
      (adjFG.homEquiv A C).symm (pullShriekIhomCompIso P hf hg B C).hom =
        (P.pushShriekComp hf hg).hom.app ((P.pullStar (f ≫ g)).obj B ⊗ A) ≫
          (P.pushShriek g hg).map ((P.pushShriek f hf).map ((P.pullStarComp f g).hom.app B ▷ A)) ≫
          ((P.shriekAdj g hg).homEquiv _ C).symm
            (((P.shriekAdj f hf).homEquiv _ ((P.pullShriek g hg).obj C)).symm
              (MonoidalClosed.uncurry φ₂)) := by
    dsimp [pullShriekIhomCompIso]
    simp only [adjFG, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    have hAssoc :
        (P.pullShriekComp hf hg).hom.app ((ihom B).obj C) ≫
          (P.pullShriek f hf).map (pullShriekIhomIso P g hg B C).hom ≫
          (pullShriekIhomIso P f hf ((P.pullStar g).obj B) ((P.pullShriek g hg).obj C)).hom ≫
          (MonoidalClosed.pre ((P.pullStarComp f g).hom.app B)).app
            ((P.pullShriek f hf).obj ((P.pullShriek g hg).obj C)) ≫
          (ihom ((P.pullStar (f ≫ g)).obj B)).map ((P.pullShriekComp hf hg).inv.app C) =
        (φ₂ ≫ (MonoidalClosed.pre ((P.pullStarComp f g).hom.app B)).app
            ((P.pullShriek f hf).obj ((P.pullShriek g hg).obj C))) ≫
          (ihom ((P.pullStar (f ≫ g)).obj B)).map ((P.pullShriekComp hf hg).inv.app C) := by
      simp only [φ₂, φ₁, Category.assoc]
    rw [hAssoc]
    change ((P.shriekAdj (f ≫ g) (G.comp_mem_E hf hg)).homEquiv _ C).symm
      (MonoidalClosed.uncurry ((φ₂ ≫ (MonoidalClosed.pre ((P.pullStarComp f g).hom.app B)).app _) ≫
        (ihom _).map ((P.pullShriekComp hf hg).inv.app C))) = _
    rw [MonoidalClosed.uncurry_natural_right, hCompInv, MonoidalClosed.uncurry_pre_app,
      Adjunction.homEquiv_naturality_left_symm]
    simp only [Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Functor.comp_map]
    rfl
  have hStep2 :
      ((P.shriekAdj f hf).homEquiv _ ((P.pullShriek g hg).obj C)).symm
          (MonoidalClosed.uncurry φ₂) =
        (P.projFormulaLeftNatIso f hf ((P.pullStar g).obj B)).hom.app A ≫
          MonoidalClosed.uncurry (((P.shriekAdj f hf).homEquiv A _).symm φ₁) := by
    have hF := pullShriekIhomIso_homEquiv_symm P f hf ((P.pullStar g).obj B)
      ((P.pullShriek g hg).obj C) A φ₁
    simp only [Adjunction.comp_homEquiv, Equiv.symm_trans_apply] at hF
    exact hF
  have hStep3 :
      ((P.shriekAdj g hg).homEquiv _ C).symm
          (MonoidalClosed.uncurry (((P.shriekAdj f hf).homEquiv A _).symm φ₁)) =
        (P.projFormulaLeftNatIso g hg B).hom.app ((P.pushShriek f hf).obj A) ≫
          MonoidalClosed.uncurry
            ((((P.shriekAdj f hf).comp (P.shriekAdj g hg)).homEquiv A ((ihom B).obj C)).symm
              ((P.pullShriekComp hf hg).hom.app ((ihom B).obj C))) := by
    have hNat : ((P.shriekAdj f hf).homEquiv A _).symm φ₁ =
        (((P.shriekAdj f hf).homEquiv A _).symm
          ((P.pullShriekComp hf hg).hom.app ((ihom B).obj C))) ≫
          (pullShriekIhomIso P g hg B C).hom := by
      dsimp [φ₁]
      rw [Adjunction.homEquiv_naturality_right_symm]
    rw [hNat]
    have hG := pullShriekIhomIso_homEquiv_symm P g hg B C ((P.pushShriek f hf).obj A)
      (((P.shriekAdj f hf).homEquiv A _).symm ((P.pullShriekComp hf hg).hom.app ((ihom B).obj C)))
    simp only [Adjunction.comp_homEquiv, Equiv.symm_trans_apply] at hG ⊢
    exact hG
  -- Step 4: Match against the LHS via the projection-formula pasting hypothesis `hcoh`.
  rw [hStep1]
  dsimp only [Functor.comp_obj]
  rw [hStep2, Adjunction.homEquiv_naturality_left_symm]
  dsimp only [Functor.comp_obj, tensorLeft, curriedTensor]
  rw [hStep3, hCompHom, MonoidalClosed.uncurry_natural_left, reassoc_of% (hcoh A),
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
  rfl

/-- **Extraordinary Base-Change Internal-Hom Compatibility**: along any Cartesian square
`sq : IsPullback p' q' q p` with $p \in E$,
$$p^!(q_* \underline{\mathrm{Hom}}_X(q^* B, E)) \cong
\underline{\mathrm{Hom}}_Y(p^* B, q'_*(p'^! E)),$$
combining extraordinary base change $p^! \circ q_* \cong q'_* \circ p'^!$, the upper-shriek
internal-Hom formula `pullShriekIhomIso`, pullback square coherence, and the push-pull
internal-Hom adjunction $q'_* \underline{\mathrm{Hom}}(q'^*(-), -) \cong
\underline{\mathrm{Hom}}(-, q'_*(-))$. -/
noncomputable def pullShriekIhomExtraordinaryIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) (B : D Z) (E : D X) :
    (P.pullShriek p hp).obj ((P.pushStar q).obj ((ihom ((P.pullStar q).obj B)).obj E)) ≅
      (ihom ((P.pullStar p).obj B)).obj
        ((P.pushStar q').obj ((P.pullShriek p' (G.baseChange_E sq hp)).obj E)) :=
  let : IsIso (MonoidalClosed.pre (mannPullStarSquareIso P sq.w B).inv) :=
    MonoidalClosed.pre_isIso (mannPullStarSquareIso P sq.w B).symm
  mannExtraordinaryBaseChangeIso P sq hp ((ihom ((P.pullStar q).obj B)).obj E) ≪≫
    (P.pushStar q').mapIso
      (pullShriekIhomIso P p' (G.baseChange_E sq hp) ((P.pullStar q).obj B) E) ≪≫
    (P.pushStar q').mapIso
      ((asIso (MonoidalClosed.pre (mannPullStarSquareIso P sq.w B).inv)).app
        ((P.pullShriek p' (G.baseChange_E sq hp)).obj E)) ≪≫
    mannPushStarIhomPullStarIso P q' ((P.pullStar p).obj B)
      ((P.pullShriek p' (G.baseChange_E sq hp)).obj E)

/-- Comparison of `pullShriekIhomIso` at $C = q_* E$ with `pullShriekIhomExtraordinaryIso`
through `mannPushStarIhomPullStarIso` and `mannExtraordinaryBaseChangeIso`:
$$p^! \underline{\mathrm{Hom}}_Z(B, q_* E) \cong \underline{\mathrm{Hom}}_Y(p^* B, p^!(q_* E)).$$ -/
noncomputable def pullShriekIhomExtraordinaryBaseChangeIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p) (B : D Z) (E : D X) :
    (P.pullShriek p hp).obj ((ihom B).obj ((P.pushStar q).obj E)) ≅
      (ihom ((P.pullStar p).obj B)).obj ((P.pullShriek p hp).obj ((P.pushStar q).obj E)) :=
  (P.pullShriek p hp).mapIso (mannPushStarIhomPullStarIso P q B E).symm ≪≫
    pullShriekIhomExtraordinaryIso P sq hp B E ≪≫
    (ihom ((P.pullStar p).obj B)).mapIso (mannExtraordinaryBaseChangeIso P sq hp E).symm

/-- Combined base-change, projection, Verdier duality, and upper-shriek internal-Hom package
along any Cartesian square `sq : IsPullback p' q' q p` with $p \in E$:
1. Beck--Chevalley base change $q^*(p_! A) \cong p'_!(q'^* A)$ and multiplicative base-change
   projection $q^*(p_!(A \otimes p^* B)) \cong p'_!(q'^* A) \otimes q^* B$,
2. Right projection formula $p_!(A \otimes p^* B) \cong p_! A \otimes B$,
3. Verdier adjunction $\mathrm{Hom}(p_! A, B) \simeq \mathrm{Hom}(A, p^! B)$ and local Verdier
   internal-Hom $p_* \underline{\mathrm{Hom}}(A, p^! B) \cong \underline{\mathrm{Hom}}(p_! A, B)$,
4. Upper-shriek internal-Hom formula
   $p^! \underline{\mathrm{Hom}}(B, C) \cong \underline{\mathrm{Hom}}(p^* B, p^! C)$,
   extraordinary base change $p^!(q_* E) \cong q'_*(p'^! E)$, and extraordinary base-change
   internal-Hom compatibility. -/
theorem properLowerShriek_baseChange_projectionFormula
    {W X Y Z : 𝒮} {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback p' q' q p) (hp : G.E p)
    (A : D Y) (B C : D Z) (E : D X) :
    Nonempty ((P.pullStar q).obj ((P.pushShriek p hp).obj A) ≅
        (P.pushShriek p' (G.baseChange_E sq hp)).obj ((P.pullStar q').obj A)) ∧
    Nonempty ((P.pullStar q).obj ((P.pushShriek p hp).obj (A ⊗ (P.pullStar p).obj B)) ≅
        (P.pushShriek p' (G.baseChange_E sq hp)).obj ((P.pullStar q').obj A) ⊗
          (P.pullStar q).obj B) ∧
    Nonempty ((P.pushShriek p hp).obj (A ⊗ (P.pullStar p).obj B) ≅
        (P.pushShriek p hp).obj A ⊗ B) ∧
    Nonempty (((P.pushShriek p hp).obj A ⟶ B) ≃ (A ⟶ (P.pullShriek p hp).obj B)) ∧
    Nonempty ((P.pushStar p).obj ((ihom A).obj ((P.pullShriek p hp).obj B)) ≅
        (ihom ((P.pushShriek p hp).obj A)).obj B) ∧
    Nonempty ((P.pullShriek p hp).obj ((ihom B).obj C) ≅
        (ihom ((P.pullStar p).obj B)).obj ((P.pullShriek p hp).obj C)) ∧
    Nonempty ((P.pullShriek p hp).obj ((P.pushStar q).obj E) ≅
        (P.pushStar q').obj ((P.pullShriek p' (G.baseChange_E sq hp)).obj E)) ∧
    Nonempty ((P.pullShriek p hp).obj ((P.pushStar q).obj ((ihom ((P.pullStar q).obj B)).obj E)) ≅
        (ihom ((P.pullStar p).obj B)).obj
          ((P.pushStar q').obj ((P.pullShriek p' (G.baseChange_E sq hp)).obj E))) :=
  ⟨⟨mannBaseChangeIso P sq hp A⟩,
   ⟨mannBaseChangeProjectionIso P sq hp A B⟩,
   ⟨mannProjectionRightIso P p hp A B⟩,
   ⟨mannVerdierHomEquiv P p hp A B⟩,
   ⟨mannLocalVerdierIso P p hp A B⟩,
   ⟨pullShriekIhomIso P p hp B C⟩,
   ⟨mannExtraordinaryBaseChangeIso P sq hp E⟩,
   ⟨pullShriekIhomExtraordinaryIso P sq hp B E⟩⟩

end BaseChangeProjectionVerdier

/-! ### 3. Cohomological Smoothness, Invertible Dualizing Twists & Concrete Example -/

section CohomologicalSmoothness

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : NagataFactorization 𝒮} {D : 𝒮 → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory.{v₂} (D X)]
  [∀ X, SymmetricCategory (D X)] [∀ X, MonoidalClosed (D X)]
  (P : ThreeFunctorSixFunctorPkg 𝒮 G D)

/-- Relative dualizing twist $\omega_f := f^! \mathbf{1}_Y \in D(X)$ of an admissible morphism
$f : X \to Y$. -/
@[expose] noncomputable def MannDualizingTwist {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) : D X :=
  (P.pullShriek f hf).obj (𝟙_ (D Y))

/-- Definitional equation for `MannDualizingTwist`. -/
theorem MannDualizingTwist_def {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    MannDualizingTwist P f hf = (P.pullShriek f hf).obj (𝟙_ (D Y)) :=
  rfl

/-- Tensor-invertibility of a dualizing twist object $L \otimes L^{-1} \cong \mathbf{1}$,
reusing `SixFunctorFormalism.IsInvertibleObject`. -/
abbrev IsInvertibleTwist {C : Type u₂} [Category.{v₂} C] [MonoidalCategory.{v₂} C] (L : C) :
    Type (max u₂ v₂) :=
  SixFunctorFormalism.IsInvertibleObject L

/-- Tensoring on the left by a tensor-invertible object is an auto-equivalence with inverse
`tensorLeft hL.inv`. -/
@[expose] def mannTwistTensorEquiv {C : Type u₂} [Category.{v₂} C] [MonoidalCategory.{v₂} C]
    [SymmetricCategory C] {L : C} (hL : IsInvertibleTwist L) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorLeft hL.inv) (tensorLeft L)
    (NatIso.ofComponents
      (fun X ↦ (λ_ X).symm ≪≫ whiskerRightIso hL.mulInvIso.symm X ≪≫ α_ L hL.inv X)
      (fun {X Y} u ↦ by
        dsimp
        simp only [whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right]))
    (NatIso.ofComponents
      (fun X ↦ (α_ hL.inv L X).symm ≪≫ whiskerRightIso hL.invMulIso X ≪≫ λ_ X)
      (fun {X Y} u ↦ by
        dsimp
        simp only [whiskerRightIso_hom, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          leftUnitor_naturality]))

/-- Left tensoring by a tensor-invertible object commutes with internal Hom:
$L \otimes \underline{\mathrm{Hom}}(B, -) \cong \underline{\mathrm{Hom}}(B, L \otimes -)$. -/
noncomputable def mannTwistIhomNatIso {C : Type u₂} [Category.{v₂} C] [MonoidalCategory.{v₂} C]
    [SymmetricCategory C] [MonoidalClosed C] {L : C} (hL : IsInvertibleTwist L) (B : C) :
    ihom B ⋙ tensorLeft L ≅ tensorLeft L ⋙ ihom B := by
  let eqv := mannTwistTensorEquiv hL
  let eLeft : tensorLeft B ⋙ tensorLeft hL.inv ≅ tensorLeft hL.inv ⋙ tensorLeft B :=
    NatIso.ofComponents
      (fun X ↦ (α_ hL.inv B X).symm ≪≫ whiskerRightIso (β_ hL.inv B) X ≪≫ α_ B hL.inv X)
      (fun {X Y} u ↦ by
        dsimp
        simp only [whiskerRightIso_hom, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right])
  exact Adjunction.rightAdjointUniq (eqv.toAdjunction.comp (ihom.adjunction B))
    (((ihom.adjunction B).comp eqv.toAdjunction).ofNatIsoLeft eLeft)

/-- Objectwise twist-Hom commutation $L \otimes \underline{\mathrm{Hom}}(B, C) \cong
\underline{\mathrm{Hom}}(B, L \otimes C)$ for any tensor-invertible object $L$. -/
noncomputable def mannTwistIhomIso {C : Type u₂} [Category.{v₂} C] [MonoidalCategory.{v₂} C]
    [SymmetricCategory C] [MonoidalClosed C] {L : C} (hL : IsInvertibleTwist L) (B C₀ : C) :
    L ⊗ (ihom B).obj C₀ ≅ (ihom B).obj (L ⊗ C₀) :=
  (mannTwistIhomNatIso hL B).app C₀

/-- Cancellation of a tensor-invertible left factor from an isomorphism $L \otimes X \cong
L \otimes Y$. -/
def mannTwistCancelLeftIso {C : Type u₂} [Category.{v₂} C] [MonoidalCategory.{v₂} C]
    [SymmetricCategory C] {L : C} (hL : IsInvertibleTwist L) {X Y : C}
    (e : L ⊗ X ≅ L ⊗ Y) : X ≅ Y :=
  ((mannTwistTensorEquiv hL).counitIso.app X).symm ≪≫
    (tensorLeft hL.inv).mapIso e ≪≫ (mannTwistTensorEquiv hL).counitIso.app Y

/-- **Mann Cohomological Smoothness**: an admissible morphism $f : X \to Y$ whose dualizing twist
$\omega_f = f^! \mathbf{1}_Y$ is tensor-invertible and for which $f^! B \cong \omega_f \otimes
f^* B$ naturally in $B \in D(Y)$. -/
structure IsMannCohomologicallySmooth {X Y : 𝒮} (f : X ⟶ Y) (hf : G.E f) :
    Type (max u₂ v₂) where
  /-- Tensor-invertibility of the dualizing twist $\omega_f = f^! \mathbf{1}_Y$. -/
  invertible : IsInvertibleTwist (MannDualizingTwist P f hf)
  /-- Canonical natural isomorphism $f^!(-) \cong \omega_f \otimes f^*(-)$. -/
  pullShriekNatIso :
    P.pullShriek f hf ≅ P.pullStar f ⋙ tensorLeft (MannDualizingTwist P f hf)

/-- Objectwise smooth upper-shriek formula $f^! B \cong \omega_f \otimes f^* B$. -/
noncomputable def IsMannCohomologicallySmooth.pullShriekIso {X Y : 𝒮} {f : X ⟶ Y} {hf : G.E f}
    (hsm : IsMannCohomologicallySmooth P f hf) (B : D Y) :
    (P.pullShriek f hf).obj B ≅ MannDualizingTwist P f hf ⊗ (P.pullStar f).obj B :=
  hsm.pullShriekNatIso.app B

/-- Bridge from `IsMannCohomologicallySmooth` to `SixFunctorFormalism.IsCohomologicallySmooth`. -/
noncomputable def IsMannCohomologicallySmooth.toSixFunctorSmooth {X Y : 𝒮}
    {f : X ⟶ Y} {hf : G.E f} (hsm : IsMannCohomologicallySmooth P f hf) :
    P.toSixFunctorFormalism.IsCohomologicallySmooth f hf where
  invertible := hsm.invertible
  pullShriekNatIso :=
    hsm.pullShriekNatIso ≪≫
      NatIso.ofComponents
        (fun B ↦ β_ (MannDualizingTwist P f hf) ((P.pullStar f).obj B))
        (fun {B₁ B₂} u ↦ by
          dsimp
          exact braiding_naturality_right (MannDualizingTwist P f hf) ((P.pullStar f).map u))

/-- Bridge from `SixFunctorFormalism.IsCohomologicallySmooth` on `P.toSixFunctorFormalism` back to
`IsMannCohomologicallySmooth`. -/
noncomputable def IsMannCohomologicallySmooth.ofSixFunctorSmooth {X Y : 𝒮}
    {f : X ⟶ Y} {hf : G.E f}
    (hsm : P.toSixFunctorFormalism.IsCohomologicallySmooth f hf) :
    IsMannCohomologicallySmooth P f hf where
  invertible := hsm.invertible
  pullShriekNatIso :=
    hsm.pullShriekNatIso ≪≫
      NatIso.ofComponents
        (fun B ↦ β_ ((P.pullStar f).obj B) (MannDualizingTwist P f hf))
        (fun {B₁ B₂} u ↦ by
          dsimp
          exact braiding_naturality_left ((P.pullStar f).map u) (MannDualizingTwist P f hf))

/-- Trivial dualizing twist $\omega_j \cong \mathbf{1}_X$ for every open immersion $j \in I$. -/
noncomputable def mannTwistOpenIso {X Y : 𝒮} {j : X ⟶ Y} (hj : G.I j) :
    MannDualizingTwist P j (G.mem_E_of_I hj) ≅ 𝟙_ (D X) :=
  (P.openPullShriekIso hj).app (𝟙_ (D Y)) ≪≫ P.pullStarUnitIso j

/-- Every open immersion $j \in I$ is cohomologically smooth with trivial dualizing twist
$\omega_j \cong \mathbf{1}_X$. -/
noncomputable def isMannCohomologicallySmoothOpen {X Y : 𝒮} {j : X ⟶ Y} (hj : G.I j) :
    IsMannCohomologicallySmooth P j (G.mem_E_of_I hj) where
  invertible :=
    SixFunctorFormalism.IsInvertibleObject.ofIso (mannTwistOpenIso P hj).symm
      ⟨𝟙_ (D X), λ_ (𝟙_ (D X))⟩
  pullShriekNatIso :=
    P.openPullShriekIso hj ≪≫
      NatIso.ofComponents
        (fun B ↦ (λ_ ((P.pullStar j).obj B)).symm ≪≫
          whiskerRightIso (mannTwistOpenIso P hj).symm ((P.pullStar j).obj B))
        (fun {B₁ B₂} u ↦ by
          dsimp
          simp only [whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange])

/-- Trivial dualizing twist $\omega_{\mathrm{id}_X} \cong \mathbf{1}_X$ for identities. -/
noncomputable def mannTwistIdIso (X : 𝒮) :
    MannDualizingTwist P (𝟙 X) (G.id_mem_E X) ≅ 𝟙_ (D X) :=
  (P.pullShriekId X).app (𝟙_ (D X))

/-- Stability of cohomological smoothness under identities. -/
noncomputable def isMannCohomologicallySmoothId (X : 𝒮) :
    IsMannCohomologicallySmooth P (𝟙 X) (G.id_mem_E X) :=
  IsMannCohomologicallySmooth.ofSixFunctorSmooth P
    (P.toSixFunctorFormalism.isCohomologicallySmoothId X)

/-- Stability of cohomological smoothness under isomorphisms $e : X \cong Y$. -/
noncomputable def isMannCohomologicallySmoothIso {X Y : 𝒮} (e : X ≅ Y) :
    IsMannCohomologicallySmooth P e.hom (G.iso_mem_E e) :=
  isMannCohomologicallySmoothOpen P (G.iso_mem_I e)

/-- **Multiplicativity of Dualizing Twists**: for composable morphisms $f : X \to Y$ and
$g : Y \to Z$ in $E$ with $f$ cohomologically smooth,
$$\omega_{f \gg g} \cong \omega_f \otimes f^* \omega_g.$$ -/
noncomputable def mannTwistCompIso {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z}
    {hf : G.E f} {hg : G.E g} (hsm_f : IsMannCohomologicallySmooth P f hf) :
    MannDualizingTwist P (f ≫ g) (G.comp_mem_E hf hg) ≅
      MannDualizingTwist P f hf ⊗ (P.pullStar f).obj (MannDualizingTwist P g hg) :=
  (P.pullShriekComp hf hg).app (𝟙_ (D Z)) ≪≫
    hsm_f.pullShriekNatIso.app (MannDualizingTwist P g hg)

/-- Stability of cohomological smoothness under composition. -/
noncomputable def isMannCohomologicallySmoothComp {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z}
    {hf : G.E f} {hg : G.E g}
    (hsm_f : IsMannCohomologicallySmooth P f hf)
    (hsm_g : IsMannCohomologicallySmooth P g hg) :
    IsMannCohomologicallySmooth P (f ≫ g) (G.comp_mem_E hf hg) :=
  IsMannCohomologicallySmooth.ofSixFunctorSmooth P
    (P.toSixFunctorFormalism.isCohomologicallySmoothComp
      (hsm_f.toSixFunctorSmooth P) (hsm_g.toSixFunctorSmooth P))

/-- **Twist-Hom Formula for Cohomologically Smooth Morphisms**:
$$\underline{\mathrm{Hom}}_X(f^* B, f^! C) \cong \omega_f \otimes
f^* \underline{\mathrm{Hom}}_Y(B, C),$$
derived by combining `pullShriekIhomIso` with $f^!(-) \cong \omega_f \otimes f^*(-)$. -/
noncomputable def mannSmoothTwistHomIso {X Y : 𝒮} {f : X ⟶ Y} {hf : G.E f}
    (hsm : IsMannCohomologicallySmooth P f hf) (B C : D Y) :
    (ihom ((P.pullStar f).obj B)).obj ((P.pullShriek f hf).obj C) ≅
      MannDualizingTwist P f hf ⊗ (P.pullStar f).obj ((ihom B).obj C) :=
  (pullShriekIhomIso P f hf B C).symm ≪≫ hsm.pullShriekNatIso.app ((ihom B).obj C)

/-- **Smooth Pullback Preserves Internal Hom**: for any cohomologically smooth morphism
$f : X \to Y$,
$$f^* \underline{\mathrm{Hom}}_Y(B, C) \cong \underline{\mathrm{Hom}}_X(f^* B, f^* C),$$
obtained by cancelling the invertible dualizing twist $\omega_f$ from `mannSmoothTwistHomIso`
and `mannTwistIhomIso`. -/
noncomputable def mannSmoothPullStarIhomIso {X Y : 𝒮} {f : X ⟶ Y} {hf : G.E f}
    (hsm : IsMannCohomologicallySmooth P f hf) (B C : D Y) :
    (P.pullStar f).obj ((ihom B).obj C) ≅
      (ihom ((P.pullStar f).obj B)).obj ((P.pullStar f).obj C) :=
  mannTwistCancelLeftIso hsm.invertible
    ((mannSmoothTwistHomIso P hsm B C).symm ≪≫
      (ihom ((P.pullStar f).obj B)).mapIso (hsm.pullShriekNatIso.app C) ≪≫
      (mannTwistIhomIso hsm.invertible ((P.pullStar f).obj B) ((P.pullStar f).obj C)).symm)

/-- **Base-Change Compatibility of Dualizing Twists**: whenever upper shriek commutes with pullback
along a square ($q'^* \circ p^! \cong p'^! \circ q^*$), the dualizing twist pulls back:
$$q'^* \omega_p \cong \omega_{p'}.$$ -/
noncomputable def mannTwistBaseChangeIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z} {hp : G.E p} {hp' : G.E p'}
    (hbc : P.pullShriek p hp ⋙ P.pullStar q' ≅ P.pullStar q ⋙ P.pullShriek p' hp') :
    (P.pullStar q').obj (MannDualizingTwist P p hp) ≅ MannDualizingTwist P p' hp' :=
  hbc.app (𝟙_ (D Z)) ≪≫ (P.pullShriek p' hp').mapIso (P.pullStarUnitIso q)

/-- Invertibility of the base-changed dualizing twist $\omega_{p'}$ when $p$ is cohomologically
smooth and $q'^* \circ p^! \cong p'^! \circ q^*$. -/
noncomputable def mannTwistBaseChangeInvertible {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z} {hp : G.E p} {hp' : G.E p'}
    (hsm : IsMannCohomologicallySmooth P p hp)
    (hbc : P.pullShriek p hp ⋙ P.pullStar q' ≅ P.pullStar q ⋙ P.pullShriek p' hp') :
    IsInvertibleTwist (MannDualizingTwist P p' hp') :=
  let : (P.pullStar q').Monoidal := P.instPullStarMonoidal q'
  SixFunctorFormalism.IsInvertibleObject.ofIso (mannTwistBaseChangeIso P hbc)
    (SixFunctorFormalism.IsInvertibleObject.map (P.pullStar q') hsm.invertible)

/-- Base-changed smooth upper-shriek formula on pulled-back objects:
$p'^!(q^* B) \cong \omega_{p'} \otimes p'^*(q^* B)$. -/
noncomputable def mannSmoothBaseChangePullShriekIso {W X Y Z : 𝒮}
    {p' : W ⟶ X} {q' : W ⟶ Y} {q : X ⟶ Z} {p : Y ⟶ Z} {hp : G.E p} {hp' : G.E p'}
    (sq : IsPullback p' q' q p) (hsm : IsMannCohomologicallySmooth P p hp)
    (hbc : P.pullShriek p hp ⋙ P.pullStar q' ≅ P.pullStar q ⋙ P.pullShriek p' hp') (B : D Z) :
    (P.pullShriek p' hp').obj ((P.pullStar q).obj B) ≅
      MannDualizingTwist P p' hp' ⊗ (P.pullStar p').obj ((P.pullStar q).obj B) :=
  (hbc.app B).symm ≪≫
    (P.pullStar q').mapIso (hsm.pullShriekNatIso.app B) ≪≫
    P.pullStarTensorIso q' (MannDualizingTwist P p hp) ((P.pullStar p).obj B) ≪≫
    tensorIso (mannTwistBaseChangeIso P hbc) (mannPullStarSquareIso P sq.w B).symm

/-- Transport cohomological smoothness from any `SixFunctorFormalism F` to
`ThreeFunctorSixFunctorPkg.ofSixFunctorFormalism F`. -/
noncomputable def isMannCohomologicallySmoothOfSixFunctor
    (F : SixFunctorFormalism 𝒮 G D) {X Y : 𝒮} {f : X ⟶ Y} {hf : G.E f}
    (hsm : F.IsCohomologicallySmooth f hf) :
    IsMannCohomologicallySmooth (ThreeFunctorSixFunctorPkg.ofSixFunctorFormalism F) f hf := by
  let P₀ := ThreeFunctorSixFunctorPkg.ofSixFunctorFormalism F
  let e : P₀.pullShriek f hf ≅ F.pullShriek f hf :=
    ThreeFunctorSixFunctorPkg.ofSixFunctorFormalismPullShriekIso F f hf
  refine ⟨SixFunctorFormalism.IsInvertibleObject.ofIso (e.app (𝟙_ (D Y))).symm hsm.invertible, ?_⟩
  exact e ≪≫ hsm.pullShriekNatIso ≪≫
    NatIso.ofComponents
      (fun B ↦ β_ ((F.pullStar f).obj B) ((F.pullShriek f hf).obj (𝟙_ (D Y))) ≪≫
        whiskerRightIso (e.app (𝟙_ (D Y))).symm ((F.pullStar f).obj B))
      (fun {B₁ B₂} u ↦ by
        change (F.pullStar f).map u ▷ (F.pullShriek f hf).obj (𝟙_ (D Y)) ≫
            ((β_ ((F.pullStar f).obj B₂) ((F.pullShriek f hf).obj (𝟙_ (D Y)))).hom ≫
              (e.app (𝟙_ (D Y))).inv ▷ (F.pullStar f).obj B₂) =
          ((β_ ((F.pullStar f).obj B₁) ((F.pullShriek f hf).obj (𝟙_ (D Y)))).hom ≫
            (e.app (𝟙_ (D Y))).inv ▷ (F.pullStar f).obj B₁) ≫
            (P₀.pullShriek f hf).obj (𝟙_ (D Y)) ◁ (F.pullStar f).map u
        rw [Category.assoc, braiding_naturality_left_assoc, whisker_exchange])

end CohomologicalSmoothness

/-! ### 4. Concrete Non-Degenerate Witness on `FiniteDiscreteSheaf` over `FintypeCat` -/

section ConcreteWitness

/-- Concrete `ThreeFunctorSixFunctorPkg` on `FiniteDiscreteSheaf` over `FintypeCat.{u}`,
reusing `finiteDiscreteNagataFactorization` and `FiniteDiscreteSheaf` from `SixFunctorDuality`. -/
noncomputable def finiteDiscreteThreeFunctorPkg :
    ThreeFunctorSixFunctorPkg FintypeCat.{u} finiteDiscreteNagataFactorization
      FiniteDiscreteSheaf :=
  ThreeFunctorSixFunctorPkg.ofSixFunctorFormalism finiteDiscreteSixFunctorFormalism

/-- Every morphism in `FintypeCat.{u}` is cohomologically smooth for
`finiteDiscreteThreeFunctorPkg`. -/
noncomputable def finiteDiscreteThreeFunctorPkgIsMannCohomologicallySmooth
    {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    IsMannCohomologicallySmooth finiteDiscreteThreeFunctorPkg f
      (finiteDiscreteNagataFactorization_mem_E f) :=
  isMannCohomologicallySmoothOfSixFunctor finiteDiscreteSixFunctorFormalism
    (finiteDiscreteIsCohomologicallySmooth f)

/-- **Concrete Non-Vacuity Witness for Mann Three-to-Six Functor Promotion and Cohomological
Smoothness**: exhibits a non-proper admissible morphism $f : X \to Y$ in `FintypeCat.{u}`
($f \notin P$ and $f_! A \not\cong f_* A$), together with an explicit cohomologically smooth
witness for $f$ with tensor-invertible dualizing twist $\omega_f = f^! \mathbf{1}_Y$, explicit
$f^! B \cong \omega_f \otimes f^* B$, and explicit
$f^! \underline{\mathrm{Hom}}(B, C) \cong \underline{\mathrm{Hom}}(f^* B, f^! C)$. -/
theorem cohomologicallySmooth_upperShriek_twistWitness :
    ∃ (X Y : FintypeCat.{u}) (f : X ⟶ Y)
      (A : FiniteDiscreteSheaf X) (B C : FiniteDiscreteSheaf Y)
      (hsm : IsMannCohomologicallySmooth finiteDiscreteThreeFunctorPkg f
        (finiteDiscreteNagataFactorization_mem_E f)),
      ¬ finiteDiscreteNagataFactorization.P f ∧
      IsEmpty ((finiteDiscreteThreeFunctorPkg.pushShriek f
          (finiteDiscreteNagataFactorization_mem_E f)).obj A ≅
        (finiteDiscreteThreeFunctorPkg.pushStar f).obj A) ∧
      Nonempty (MannDualizingTwist finiteDiscreteThreeFunctorPkg f
          (finiteDiscreteNagataFactorization_mem_E f) ⊗ hsm.invertible.inv ≅
        𝟙_ (FiniteDiscreteSheaf X)) ∧
      Nonempty ((finiteDiscreteThreeFunctorPkg.pullShriek f
          (finiteDiscreteNagataFactorization_mem_E f)).obj B ≅
        MannDualizingTwist finiteDiscreteThreeFunctorPkg f
          (finiteDiscreteNagataFactorization_mem_E f) ⊗
        (finiteDiscreteThreeFunctorPkg.pullStar f).obj B) ∧
      Nonempty ((finiteDiscreteThreeFunctorPkg.pullShriek f
          (finiteDiscreteNagataFactorization_mem_E f)).obj ((ihom B).obj C) ≅
        (ihom ((finiteDiscreteThreeFunctorPkg.pullStar f).obj B)).obj
          ((finiteDiscreteThreeFunctorPkg.pullShriek f
            (finiteDiscreteNagataFactorization_mem_E f)).obj C)) := by
  obtain ⟨X, Y, f, A, B, hNotP, hEmpty, _, _⟩ :=
    finiteDiscrete_exists_nonProper_notIso_pushStar.{u}
  let hf := finiteDiscreteNagataFactorization_mem_E f
  let hsm := finiteDiscreteThreeFunctorPkgIsMannCohomologicallySmooth f
  refine ⟨X, Y, f, A, B, B, hsm, hNotP, ?_, ⟨hsm.invertible.mulInvIso⟩,
    ⟨hsm.pullShriekIso finiteDiscreteThreeFunctorPkg B⟩,
    ⟨pullShriekIhomIso finiteDiscreteThreeFunctorPkg f hf B B⟩⟩
  refine ⟨fun e ↦ hEmpty.false ?_⟩
  exact e ≪≫
    (ThreeFunctorSixFunctorPkg.ofSixFunctorFormalismPushStarIso
      finiteDiscreteSixFunctorFormalism f).app A

end ConcreteWitness

end PaperLib.Condensed.SixFunctors
