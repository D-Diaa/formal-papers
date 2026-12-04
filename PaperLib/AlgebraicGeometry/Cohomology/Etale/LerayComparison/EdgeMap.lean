/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.AlgebraicGeometry.Sites.ZariskiComparison
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge

import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Zariski–Nisnevich–Étale Leray Edge Maps, Higher Direct Images, and Degree-One Separation

For a scheme $X$, this module constructs the Leray edge homomorphisms across the Zariski, small
Nisnevich, and small étale sites (`nisnevichToEtaleLerayEdge`, `zariskiToEtaleLerayEdge`, and
`zariskiToNisnevichLerayEdge`), proves naturality, degree-$0$ bijectivity (`AddEquiv`s),
degree-$1$ injectivity, site-composition compatibility, sheafified cohomology-presheaf descriptions
of higher direct images $R^q \varepsilon_{X,*}$, $R^q \pi_{X,*}$, and
$R^q \varepsilon^{\mathrm{Nis}}_{X,*}$, Leray acyclicity criteria, local-ring Zariski acyclicity,
and degree-$1$ non-surjectivity for $\mu_2$ over $\mathrm{Spec}(\mathbb{Q})$. All declarations
live in `namespace PaperLib.AlgebraicGeometry.Cohomology`, and all results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

All public declarations live in `namespace PaperLib.AlgebraicGeometry.Cohomology`:

- `nisnevichToEtaleLerayEdge`, `zariskiToEtaleLerayEdge`, `zariskiToNisnevichLerayEdge`: Leray
  edge homomorphisms across Zariski, Nisnevich, and étale sites.
- `nisnevichToEtaleLerayEdgeZeroAddEquiv`, `zariskiToEtaleLerayEdgeZeroAddEquiv`,
  `zariskiToNisnevichLerayEdgeZeroAddEquiv`: degree-$0$ additive equivalences on global cohomology.
- `smallEtaleToOpensHigherDirectImageObjIsoSheafify`,
  `smallEtaleToNisnevichHigherDirectImageObjIsoSheafify`,
  `smallNisnevichToOpensHigherDirectImageObjIsoSheafify`: sheafified cohomology-presheaf
  descriptions of higher direct images.

## Main results

- `nisnevichToEtaleLerayEdge_naturality`, `zariskiToEtaleLerayEdge_naturality`,
  `zariskiToNisnevichLerayEdge_naturality`, `nisnevichToEtaleLerayEdge_zero_bijective`,
  `zariskiToEtaleLerayEdge_zero_bijective`, `zariskiToNisnevichLerayEdge_zero_bijective`,
  `nisnevichToEtaleLerayEdge_one_injective`, `zariskiToEtaleLerayEdge_one_injective`,
  `zariskiToNisnevichLerayEdge_one_injective`, `zariskiToEtaleLerayEdge_eq_comp`: naturality,
  degree-$0$ bijectivity, degree-$1$ injectivity, and site-composition compatibility.
- `zariskiToEtaleLerayEdge_bijective_of_isZero_higherDirectImage`,
  `zariskiToEtaleLerayEdge_injective_of_isZero_higherDirectImage`,
  `nisnevichToEtaleLerayEdge_bijective_of_isZero_higherDirectImage`,
  `nisnevichToEtaleLerayEdge_injective_of_isZero_higherDirectImage`,
  `zariskiToNisnevichLerayEdge_bijective_of_isZero_higherDirectImage`,
  `zariskiToNisnevichLerayEdge_injective_of_isZero_higherDirectImage`: Leray acyclicity criteria.
- `instIsLocalSiteOpensSpec`, `subsingleton_H_succ_opens_spec_of_isLocalRing`,
  `not_surjective_zariskiToEtaleLerayEdge_one_mu_two_rat`,
  `not_surjective_nisnevichToEtaleLerayEdge_one_mu_two_rat`: local-ring Zariski acyclicity and
  degree-$1$ separation over $\mathrm{Spec}(\mathbb{Q})$.

## References

- [A. Grothendieck, M. Artin, and J. L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1*][sga-4-tome-1] (1972), Lecture Notes in Mathematics **269**,
  Springer, Exposés I–IV, doi:10.1007/BFb0081551, Zbl 0234.00007.
- [U. Görtz and T. Wedhorn, *Algebraic geometry II: cohomology of schemes*][goertz-wedhorn-2]
  (2023), Springer Studium Mathematik -- Master, Springer Spektrum, Ch. 21,
  doi:10.1007/978-3-658-43031-3, ISBN 978-3-658-43031-3, Zbl 7802900.
- [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018),
  Section 21.14 (Tags 072X, 072Z, 0732, 0733, 08J6).

## Tags

étale cohomology, Nisnevich topology, Zariski topology, Leray edge map, higher direct image,
local site
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open scoped _root_.AlgebraicGeometry.Scheme

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology

noncomputable section

/-! ### Local sheafification, Ext, and exactness instances -/

/-- Named local sheafification instance for abelian presheaves on `Opens X`. -/
local instance (priority := high) instHasSheafifyOpensAddCommGrpCat (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  TopCat.hasSheafify_addCommGrpCat X.toTopCat

/-- Named local `HasExt` instance for abelian Zariski sheaves on `Opens X`. -/
local instance (priority := high) instHasExtSheafOpensAddCommGrpCat (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) _
      CategoryTheory.sheafIsAbelian :=
  TopCat.Sheaf.hasExt_addCommGrpCat X.toTopCat

/-- Named local sheafification instance for abelian presheaves on `X.smallNisnevichTopology`. -/
local instance (priority := high) instHasSheafifySmallNisnevichAddCommGrpCat (X : Scheme.{u}) :
    HasSheafify X.smallNisnevichTopology AddCommGrpCat.{u} := inferInstance

/-- Named local `HasExt` instance for abelian sheaves on `X.smallNisnevichTopology`. -/
local instance (priority := high) instHasExtSheafSmallNisnevichAddCommGrpCat (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) _
      CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}))

/-- Named local sheafification instance for abelian presheaves on `X.smallEtaleTopology`. -/
local instance (priority := high) instHasSheafifySmallEtaleAddCommGrpCat (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance

/-- Named local `HasExt` instance for abelian sheaves on `X.smallEtaleTopology`. -/
local instance (priority := high) instHasExtSheafSmallEtaleAddCommGrpCat (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _
      CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))

/-- Named local `EnoughInjectives` instance for abelian sheaves on `X.smallNisnevichTopology`. -/
local instance (priority := high) instEnoughInjectivesSmallNisnevichAddCommGrpCat (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) := inferInstance

/-- Named local `EnoughInjectives` instance for abelian sheaves on `X.smallEtaleTopology`. -/
local instance (priority := high) instEnoughInjectivesSmallEtaleAddCommGrpCat (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := inferInstance

/-- Named local `PreservesFiniteLimits` instance for `X.opensToSmallNisnevichPullback`. -/
local instance (priority := high) instPreservesFiniteLimitsOpensToSmallNisnevichPullback
    (X : Scheme.{u}) :
    PreservesFiniteLimits (X.opensToSmallNisnevichPullback AddCommGrpCat.{u}) :=
  have := X.instPreservesFiniteLimitsLanOpensToEtaleOp AddCommGrpCat.{u}
    (FA := (· →+ ·)) (CA := AddCommGrpCat.carrier)
  X.instPreservesFiniteLimitsOpensToSmallNisnevichPullback AddCommGrpCat.{u}

/-- Named local `PreservesFiniteLimits` instance for `X.opensToSmallEtalePullback`. -/
local instance (priority := high) instPreservesFiniteLimitsOpensToSmallEtalePullback
    (X : Scheme.{u}) :
    PreservesFiniteLimits (X.opensToSmallEtalePullback AddCommGrpCat.{u}) :=
  have := X.instPreservesFiniteLimitsLanOpensToEtaleOp AddCommGrpCat.{u}
    (FA := (· →+ ·)) (CA := AddCommGrpCat.carrier)
  X.instPreservesFiniteLimitsOpensToSmallEtalePullback AddCommGrpCat.{u}

/-- Named local `PreservesFiniteLimits` instance for `X.smallNisnevichToEtalePullback`. -/
local instance (priority := high) instPreservesFiniteLimitsSmallNisnevichToEtalePullback
    (X : Scheme.{u}) :
    PreservesFiniteLimits (X.smallNisnevichToEtalePullback AddCommGrpCat.{u}) :=
  X.instPreservesFiniteLimitsSmallNisnevichToEtalePullback AddCommGrpCat.{u}

/-! ### Leray comparison edge maps and higher direct images -/

section LerayComparison

variable (X : Scheme.{u})

/-- Inverse image `smallNisnevichToEtalePullback` on abelian sheaves is additive. -/
scoped instance instAdditiveSmallNisnevichToEtalePullback :
    (X.smallNisnevichToEtalePullback AddCommGrpCat.{u}).Additive :=
  Functor.sheafPullback_additive (𝟭 X.Etale)
    (J := X.smallNisnevichTopology) (K := X.smallEtaleTopology)

/-- Inverse image `smallNisnevichToEtalePullback` on abelian sheaves preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsSmallNisnevichToEtalePullback :
    PreservesFiniteColimits (X.smallNisnevichToEtalePullback AddCommGrpCat.{u}) :=
  Functor.preservesFiniteColimits_sheafPullback (𝟭 X.Etale)
    (J := X.smallNisnevichTopology) (K := X.smallEtaleTopology)

/-- Inverse image `opensToSmallNisnevichPullback` on abelian sheaves is additive. -/
scoped instance instAdditiveOpensToSmallNisnevichPullback :
    (X.opensToSmallNisnevichPullback AddCommGrpCat.{u}).Additive :=
  Functor.sheafPullback_additive X.opensToEtale
    (J := Opens.grothendieckTopology X) (K := X.smallNisnevichTopology)

/-- Inverse image `opensToSmallNisnevichPullback` on abelian sheaves preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsOpensToSmallNisnevichPullback :
    PreservesFiniteColimits (X.opensToSmallNisnevichPullback AddCommGrpCat.{u}) :=
  Functor.preservesFiniteColimits_sheafPullback X.opensToEtale
    (J := Opens.grothendieckTopology X) (K := X.smallNisnevichTopology)

/-- Inverse image `opensToSmallEtalePullback` on abelian sheaves is additive. -/
scoped instance instAdditiveOpensToSmallEtalePullback :
    (X.opensToSmallEtalePullback AddCommGrpCat.{u}).Additive :=
  Functor.sheafPullback_additive X.opensToEtale
    (J := Opens.grothendieckTopology X) (K := X.smallEtaleTopology)

/-- Inverse image `opensToSmallEtalePullback` on abelian sheaves preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsOpensToSmallEtalePullback :
    PreservesFiniteColimits (X.opensToSmallEtalePullback AddCommGrpCat.{u}) :=
  Functor.preservesFiniteColimits_sheafPullback X.opensToEtale
    (J := Opens.grothendieckTopology X) (K := X.smallEtaleTopology)

/-- Direct image `smallEtaleToNisnevichPushforward` on abelian sheaves is additive. -/
scoped instance instAdditiveSmallEtaleToNisnevichPushforward :
    (X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Direct image `smallNisnevichToOpensPushforward` on abelian sheaves is additive. -/
scoped instance instAdditiveSmallNisnevichToOpensPushforward :
    (X.smallNisnevichToOpensPushforward AddCommGrpCat.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Direct image `smallEtaleToOpensPushforward` on abelian sheaves is additive. -/
scoped instance instAdditiveSmallEtaleToOpensPushforward :
    (X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

private local instance instIsIsoSmallNisnevichToEtaleConstantSheafInv :
    IsIso (X := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ)))
      (Y := (X.smallNisnevichToEtalePullback AddCommGrpCat.{u}).obj
        ((constantSheaf X.smallNisnevichTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ))))
      ((𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv := by
  let i := (𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))
  exact ⟨i.hom, i.inv_hom_id, i.hom_inv_id⟩

private local instance instIsIsoOpensToSmallEtaleConstantSheafInv :
    IsIso (X := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ)))
      (Y := (X.opensToSmallEtalePullback AddCommGrpCat.{u}).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (.of (ULift.{u} ℤ))))
      (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv := by
  let i := X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))
  exact ⟨i.hom, i.inv_hom_id, i.hom_inv_id⟩

private local instance instIsIsoOpensToSmallNisnevichConstantSheafInv :
    IsIso (X := (constantSheaf X.smallNisnevichTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ)))
      (Y := (X.opensToSmallNisnevichPullback AddCommGrpCat.{u}).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (.of (ULift.{u} ℤ))))
      (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))).inv := by
  let i := X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))
  exact ⟨i.hom, i.inv_hom_id, i.hom_inv_id⟩

/-- Nisnevich-to-étale Leray edge map `H^n(X_Nis, π_{X,*} F) →+ H^n(X_ét, F)`. -/
@[expose] def nisnevichToEtaleLerayEdge
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj F).H n →+ F.H n :=
  Sheaf.H.lerayEdge (X.smallNisnevichToEtaleAdjunction AddCommGrpCat.{u})
    ((𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv F n

/-- Definitional expansion of `nisnevichToEtaleLerayEdge`. -/
theorem nisnevichToEtaleLerayEdge_def
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    nisnevichToEtaleLerayEdge X F n =
      Sheaf.H.lerayEdge (X.smallNisnevichToEtaleAdjunction AddCommGrpCat.{u})
        ((𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv F n := rfl

/-- Evaluates `nisnevichToEtaleLerayEdge` as cohomology pullback followed by the adjunction counit
map. -/
@[simp, grind =] lemma nisnevichToEtaleLerayEdge_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (x : ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj F).H n) :
    nisnevichToEtaleLerayEdge X F n x =
      Sheaf.H.map ((X.smallNisnevichToEtaleAdjunction AddCommGrpCat.{u}).counit.app F) n
        (Sheaf.H.pullback (X.smallNisnevichToEtalePullback AddCommGrpCat.{u})
          ((𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
            X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv
          ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj F) n x) :=
  Sheaf.H.lerayEdge_apply _ _ x

/-- Zariski-to-étale Leray edge map `H^n_Zar(X, ε_{X,*} F) →+ H^n(X_ét, F)`. -/
@[expose] def zariskiToEtaleLerayEdge
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj F).H n →+ F.H n :=
  Sheaf.H.lerayEdge (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv F n

/-- Definitional expansion of `zariskiToEtaleLerayEdge`. -/
theorem zariskiToEtaleLerayEdge_def
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    zariskiToEtaleLerayEdge X F n =
      Sheaf.H.lerayEdge (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u})
        (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv F n := rfl

/-- Evaluates `zariskiToEtaleLerayEdge` as cohomology pullback followed by the adjunction counit
map. -/
@[simp, grind =] lemma zariskiToEtaleLerayEdge_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (x : ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj F).H n) :
    zariskiToEtaleLerayEdge X F n x =
      Sheaf.H.map ((X.opensToSmallEtaleAdjunction AddCommGrpCat.{u}).counit.app F) n
        (Sheaf.H.pullback (X.opensToSmallEtalePullback AddCommGrpCat.{u})
          (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv
          ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj F) n x) :=
  Sheaf.H.lerayEdge_apply _ _ x

/-- Zariski-to-Nisnevich Leray edge map `H^n_Zar(X, ε^{Nis}_{X,*} G) →+ H^n(X_Nis, G)`. -/
@[expose] def zariskiToNisnevichLerayEdge
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    ((X.smallNisnevichToOpensPushforward AddCommGrpCat.{u}).obj G).H n →+ G.H n :=
  Sheaf.H.lerayEdge (X.opensToSmallNisnevichAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))).inv G n

/-- Definitional expansion of `zariskiToNisnevichLerayEdge`. -/
theorem zariskiToNisnevichLerayEdge_def
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    zariskiToNisnevichLerayEdge X G n =
      Sheaf.H.lerayEdge (X.opensToSmallNisnevichAdjunction AddCommGrpCat.{u})
        (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))).inv G n :=
  rfl

/-- Evaluates `zariskiToNisnevichLerayEdge` as cohomology pullback followed by the adjunction counit
map. -/
@[simp, grind =] lemma zariskiToNisnevichLerayEdge_apply
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ)
    (x : ((X.smallNisnevichToOpensPushforward AddCommGrpCat.{u}).obj G).H n) :
    zariskiToNisnevichLerayEdge X G n x =
      Sheaf.H.map ((X.opensToSmallNisnevichAdjunction AddCommGrpCat.{u}).counit.app G) n
        (Sheaf.H.pullback (X.opensToSmallNisnevichPullback AddCommGrpCat.{u})
          (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))).inv
          ((X.smallNisnevichToOpensPushforward AddCommGrpCat.{u}).obj G) n x) :=
  Sheaf.H.lerayEdge_apply _ _ x

/-- Naturality of `nisnevichToEtaleLerayEdge` in the coefficient sheaf. -/
theorem nisnevichToEtaleLerayEdge_naturality
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F₁ ⟶ F₂) (n : ℕ)
    (x : ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj F₁).H n) :
    nisnevichToEtaleLerayEdge X F₂ n
        (Sheaf.H.map ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).map φ) n x) =
      Sheaf.H.map φ n (nisnevichToEtaleLerayEdge X F₁ n x) :=
  Sheaf.H.lerayEdge_naturality _ _ φ x

/-- Naturality of `zariskiToEtaleLerayEdge` in the coefficient sheaf. -/
theorem zariskiToEtaleLerayEdge_naturality
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F₁ ⟶ F₂) (n : ℕ)
    (x : ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj F₁).H n) :
    zariskiToEtaleLerayEdge X F₂ n
        (Sheaf.H.map ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).map φ) n x) =
      Sheaf.H.map φ n (zariskiToEtaleLerayEdge X F₁ n x) :=
  Sheaf.H.lerayEdge_naturality _ _ φ x

/-- Naturality of `zariskiToNisnevichLerayEdge` in the coefficient sheaf. -/
theorem zariskiToNisnevichLerayEdge_naturality
    {G₁ G₂ : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}} (φ : G₁ ⟶ G₂) (n : ℕ)
    (x : ((X.smallNisnevichToOpensPushforward AddCommGrpCat.{u}).obj G₁).H n) :
    zariskiToNisnevichLerayEdge X G₂ n
        (Sheaf.H.map ((X.smallNisnevichToOpensPushforward AddCommGrpCat.{u}).map φ) n x) =
      Sheaf.H.map φ n (zariskiToNisnevichLerayEdge X G₁ n x) :=
  Sheaf.H.lerayEdge_naturality _ _ φ x

/-- In degree `0`, `nisnevichToEtaleLerayEdge` is bijective. -/
theorem nisnevichToEtaleLerayEdge_zero_bijective
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (nisnevichToEtaleLerayEdge X F 0) :=
  Sheaf.H.lerayEdge_zero_bijective (X.smallNisnevichToEtaleAdjunction AddCommGrpCat.{u})
    ((𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv F

/-- In degree `0`, `zariskiToEtaleLerayEdge` is bijective. -/
theorem zariskiToEtaleLerayEdge_zero_bijective
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (zariskiToEtaleLerayEdge X F 0) :=
  Sheaf.H.lerayEdge_zero_bijective (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv F

/-- In degree `0`, `zariskiToNisnevichLerayEdge` is bijective. -/
theorem zariskiToNisnevichLerayEdge_zero_bijective
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) :
    Function.Bijective (zariskiToNisnevichLerayEdge X G 0) :=
  Sheaf.H.lerayEdge_zero_bijective (X.opensToSmallNisnevichAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))).inv G

/-- Degree-`0` additive equivalence `H^0(X_Nis, π_{X,*} F) ≃+ H^0(X_ét, F)`. -/
@[expose] def nisnevichToEtaleLerayEdgeZeroAddEquiv
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj F).H 0 ≃+ F.H 0 :=
  AddEquiv.ofBijective (nisnevichToEtaleLerayEdge X F 0)
    (nisnevichToEtaleLerayEdge_zero_bijective X F)

/-- Definitional expansion of `nisnevichToEtaleLerayEdgeZeroAddEquiv`. -/
theorem nisnevichToEtaleLerayEdgeZeroAddEquiv_def
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    nisnevichToEtaleLerayEdgeZeroAddEquiv X F =
      AddEquiv.ofBijective (nisnevichToEtaleLerayEdge X F 0)
        (nisnevichToEtaleLerayEdge_zero_bijective X F) := rfl

/-- Evaluates `nisnevichToEtaleLerayEdgeZeroAddEquiv` via `nisnevichToEtaleLerayEdge` in
degree `0`. -/
@[simp, grind =] lemma nisnevichToEtaleLerayEdgeZeroAddEquiv_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (x : ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj F).H 0) :
    nisnevichToEtaleLerayEdgeZeroAddEquiv X F x = nisnevichToEtaleLerayEdge X F 0 x := rfl

/-- Right inverse cancellation for `nisnevichToEtaleLerayEdge` in degree `0` against
`nisnevichToEtaleLerayEdgeZeroAddEquiv.symm`. -/
@[grind =] lemma nisnevichToEtaleLerayEdge_zero_symm_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (y : F.H 0) :
    nisnevichToEtaleLerayEdge X F 0 ((nisnevichToEtaleLerayEdgeZeroAddEquiv X F).symm y) = y :=
  (nisnevichToEtaleLerayEdgeZeroAddEquiv X F).apply_symm_apply y

/-- Degree-`0` additive equivalence `H^0_Zar(X, ε_{X,*} F) ≃+ H^0(X_ét, F)`. -/
@[expose] def zariskiToEtaleLerayEdgeZeroAddEquiv
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj F).H 0 ≃+ F.H 0 :=
  AddEquiv.ofBijective (zariskiToEtaleLerayEdge X F 0)
    (zariskiToEtaleLerayEdge_zero_bijective X F)

/-- Definitional expansion of `zariskiToEtaleLerayEdgeZeroAddEquiv`. -/
theorem zariskiToEtaleLerayEdgeZeroAddEquiv_def
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    zariskiToEtaleLerayEdgeZeroAddEquiv X F =
      AddEquiv.ofBijective (zariskiToEtaleLerayEdge X F 0)
        (zariskiToEtaleLerayEdge_zero_bijective X F) := rfl

/-- Evaluates `zariskiToEtaleLerayEdgeZeroAddEquiv` via `zariskiToEtaleLerayEdge` in
degree `0`. -/
@[simp, grind =] lemma zariskiToEtaleLerayEdgeZeroAddEquiv_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (x : ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj F).H 0) :
    zariskiToEtaleLerayEdgeZeroAddEquiv X F x = zariskiToEtaleLerayEdge X F 0 x := rfl

/-- Right inverse cancellation for `zariskiToEtaleLerayEdge` in degree `0` against
`zariskiToEtaleLerayEdgeZeroAddEquiv.symm`. -/
@[grind =] lemma zariskiToEtaleLerayEdge_zero_symm_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (y : F.H 0) :
    zariskiToEtaleLerayEdge X F 0 ((zariskiToEtaleLerayEdgeZeroAddEquiv X F).symm y) = y :=
  (zariskiToEtaleLerayEdgeZeroAddEquiv X F).apply_symm_apply y

/-- Degree-`0` additive equivalence `H^0_Zar(X, ε^{Nis}_{X,*} G) ≃+ H^0(X_Nis, G)`. -/
@[expose] def zariskiToNisnevichLerayEdgeZeroAddEquiv
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) :
    ((X.smallNisnevichToOpensPushforward AddCommGrpCat.{u}).obj G).H 0 ≃+ G.H 0 :=
  AddEquiv.ofBijective (zariskiToNisnevichLerayEdge X G 0)
    (zariskiToNisnevichLerayEdge_zero_bijective X G)

/-- Definitional expansion of `zariskiToNisnevichLerayEdgeZeroAddEquiv`. -/
theorem zariskiToNisnevichLerayEdgeZeroAddEquiv_def
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) :
    zariskiToNisnevichLerayEdgeZeroAddEquiv X G =
      AddEquiv.ofBijective (zariskiToNisnevichLerayEdge X G 0)
        (zariskiToNisnevichLerayEdge_zero_bijective X G) := rfl

/-- Evaluates `zariskiToNisnevichLerayEdgeZeroAddEquiv` via `zariskiToNisnevichLerayEdge` in
degree `0`. -/
@[simp, grind =] lemma zariskiToNisnevichLerayEdgeZeroAddEquiv_apply
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u})
    (x : ((X.smallNisnevichToOpensPushforward AddCommGrpCat.{u}).obj G).H 0) :
    zariskiToNisnevichLerayEdgeZeroAddEquiv X G x = zariskiToNisnevichLerayEdge X G 0 x := rfl

/-- Right inverse cancellation for `zariskiToNisnevichLerayEdge` in degree `0` against
`zariskiToNisnevichLerayEdgeZeroAddEquiv.symm`. -/
@[grind =] lemma zariskiToNisnevichLerayEdge_zero_symm_apply
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (y : G.H 0) :
    zariskiToNisnevichLerayEdge X G 0 ((zariskiToNisnevichLerayEdgeZeroAddEquiv X G).symm y) = y :=
  (zariskiToNisnevichLerayEdgeZeroAddEquiv X G).apply_symm_apply y

/-- In degree `1`, `nisnevichToEtaleLerayEdge` is injective. -/
theorem nisnevichToEtaleLerayEdge_one_injective
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Injective (nisnevichToEtaleLerayEdge X F 1) :=
  Sheaf.H.lerayEdge_one_injective (X.smallNisnevichToEtaleAdjunction AddCommGrpCat.{u})
    ((𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv F

/-- In degree `1`, `zariskiToEtaleLerayEdge` is injective. -/
theorem zariskiToEtaleLerayEdge_one_injective
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Injective (zariskiToEtaleLerayEdge X F 1) :=
  Sheaf.H.lerayEdge_one_injective (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv F

/-- In degree `1`, `zariskiToNisnevichLerayEdge` is injective. -/
theorem zariskiToNisnevichLerayEdge_one_injective
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) :
    Function.Injective (zariskiToNisnevichLerayEdge X G 1) :=
  Sheaf.H.lerayEdge_one_injective (X.opensToSmallNisnevichAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))).inv G

private lemma lerayEdge_congr_leftAdjointUniq
    {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    {pb₁ pb₂ : Sheaf J AddCommGrpCat.{u} ⥤ Sheaf K AddCommGrpCat.{u}}
    [pb₁.Additive] [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    [pb₂.Additive] [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂]
    {pf : Sheaf K AddCommGrpCat.{u} ⥤ Sheaf J AddCommGrpCat.{u}} (adj₁ : pb₁ ⊣ pf) (adj₂ : pb₂ ⊣ pf)
    (c₁ : (constantSheaf K AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ)) ⟶
      pb₁.obj ((constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ))))
    (c₂ : (constantSheaf K AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ)) ⟶
      pb₂.obj ((constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ))))
    (hc : c₁ ≫ (Adjunction.leftAdjointUniq adj₁ adj₂).hom.app _ = c₂)
    (F : Sheaf K AddCommGrpCat.{u}) (n : ℕ) (x : (pf.obj F).H n) :
    Sheaf.H.lerayEdge adj₁ c₁ F n x = Sheaf.H.lerayEdge adj₂ c₂ F n x := by
  let e := Adjunction.leftAdjointUniq adj₁ adj₂
  rw [Sheaf.H.lerayEdge_apply, Sheaf.H.lerayEdge_apply,
    ← Adjunction.leftAdjointUniq_hom_app_counit adj₁ adj₂ F, Sheaf.H.map_comp_apply]
  congr 1
  rw [Sheaf.H.pullback_apply, Sheaf.H.pullback_apply, Sheaf.H.map_apply,
    Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (zero_add n),
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp x e.hom,
    ← Abelian.Ext.comp_assoc _ _ _ rfl (zero_add n) (zero_add n), Abelian.Ext.mk₀_comp_mk₀, hc]

private lemma sheafPullbackConstantSheafIso_inv_comp_leftAdjointUniq
    {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
    {K L : GrothendieckTopology D} (u₀ : C ⥤ D) [u₀.Final]
    [u₀.IsContinuous J K] [(𝟭 D).IsContinuous K L] [u₀.IsContinuous J L]
    [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
    [HasWeakSheafify L AddCommGrpCat.{u}]
    [(u₀.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsRightAdjoint]
    [((𝟭 D).sheafPushforwardContinuous AddCommGrpCat.{u} K L).IsRightAdjoint]
    [(u₀.sheafPushforwardContinuous AddCommGrpCat.{u} J L).IsRightAdjoint] :
    let Z₀ := AddCommGrpCat.of (ULift.{u} ℤ)
    let pb₂ := (𝟭 D).sheafPullback AddCommGrpCat.{u} K L
    let pf₁ := u₀.sheafPushforwardContinuous AddCommGrpCat.{u} J K
    let pf₂ := (𝟭 D).sheafPushforwardContinuous AddCommGrpCat.{u} K L
    let adj₁ := u₀.sheafAdjunctionContinuous AddCommGrpCat.{u} J K
    let adj₂ := (𝟭 D).sheafAdjunctionContinuous AddCommGrpCat.{u} K L
    let adj₁₂ : u₀.sheafPullback AddCommGrpCat.{u} J L ⊣ (pf₂ ⋙ pf₁) :=
      u₀.sheafAdjunctionContinuous AddCommGrpCat.{u} J L
    let i₁ := u₀.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J K Z₀
    let i₂ := (𝟭 D).sheafPullbackConstantSheafIso AddCommGrpCat.{u} K L Z₀
    let i₁₂ := u₀.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J L Z₀
    (i₂.inv ≫ pb₂.map i₁.inv) ≫
      (Adjunction.leftAdjointUniq (adj₁.comp adj₂) adj₁₂).hom.app
        ((constantSheaf J AddCommGrpCat.{u}).obj Z₀) = i₁₂.inv := by
  intro Z₀ pb₂ pf₁ pf₂ adj₁ adj₂ adj₁₂ i₁ i₂ i₁₂
  let pb₁ := u₀.sheafPullback AddCommGrpCat.{u} J K
  let pb₁₂ := u₀.sheafPullback AddCommGrpCat.{u} J L
  let eL := Adjunction.leftAdjointUniq (adj₁.comp adj₂) adj₁₂
  let PJ := (Functor.const Cᵒᵖ).obj Z₀
  let cJ := (presheafToSheaf J AddCommGrpCat.{u}).obj PJ
  let cK := (presheafToSheaf K AddCommGrpCat.{u}).obj ((Functor.const Dᵒᵖ).obj Z₀)
  let cL := (presheafToSheaf L AddCommGrpCat.{u}).obj ((Functor.const Dᵒᵖ).obj Z₀)
  let h₁ : pb₁.obj cJ ⟶ cK := u₀.sheafPullbackConstantSheafHom AddCommGrpCat.{u} J K Z₀
  let h₂ : pb₂.obj cK ⟶ cL := (𝟭 D).sheafPullbackConstantSheafHom AddCommGrpCat.{u} K L Z₀
  let h₁₂ : pb₁₂.obj cJ ⟶ cL := u₀.sheafPullbackConstantSheafHom AddCommGrpCat.{u} J L Z₀
  -- Step 1: Identify `eL.hom.app cJ ≫ h₁₂` with `pb₂.map h₁ ≫ h₂` via adjunction hom-equivalences.
  have hhom : eL.hom.app cJ ≫ h₁₂ = pb₂.map h₁ ≫ h₂ := by
    let sJ := sheafificationAdjunction J AddCommGrpCat.{u}
    apply ((adj₁.comp adj₂).homEquiv cJ cL).injective
    apply (sJ.homEquiv PJ ((pf₂ ⋙ pf₁).obj cL)).injective
    have hlhs : ((adj₁.comp adj₂).homEquiv cJ cL) (eL.hom.app cJ ≫ h₁₂) =
        (adj₁₂.homEquiv cJ cL) h₁₂ := by
      calc
        ((adj₁.comp adj₂).homEquiv cJ cL) (eL.hom.app cJ ≫ h₁₂)
            = (adj₁.comp adj₂).unit.app cJ ≫ (pf₂ ⋙ pf₁).map (eL.hom.app cJ ≫ h₁₂) :=
          Adjunction.homEquiv_unit (adj₁.comp adj₂) cJ cL (eL.hom.app cJ ≫ h₁₂)
        _ = ((adj₁.comp adj₂).unit.app cJ ≫ (pf₂ ⋙ pf₁).map (eL.hom.app cJ)) ≫
            (pf₂ ⋙ pf₁).map h₁₂ := by
          rw [(pf₂ ⋙ pf₁).map_comp, Category.assoc]
        _ = adj₁₂.unit.app cJ ≫ (pf₂ ⋙ pf₁).map h₁₂ := by
          rw [Adjunction.unit_leftAdjointUniq_hom_app (adj₁.comp adj₂) adj₁₂ cJ]
        _ = (adj₁₂.homEquiv cJ cL) h₁₂ :=
          (Adjunction.homEquiv_unit adj₁₂ cJ cL h₁₂).symm
    have hrhs : ((adj₁.comp adj₂).homEquiv cJ cL) (pb₂.map h₁ ≫ h₂) =
        adj₁.homEquiv cJ (pf₂.obj cL) (h₁ ≫ adj₂.homEquiv cK cL h₂) :=
      congrArg (adj₁.homEquiv cJ (pf₂.obj cL)) (adj₂.homEquiv_naturality_left h₁ h₂)
    have h12 := u₀.homEquiv_sheafPullbackConstantSheafHom_comp AddCommGrpCat.{u} J L Z₀ (𝟙 cL)
    rw [Category.comp_id] at h12
    have h1 := u₀.homEquiv_sheafPullbackConstantSheafHom_comp AddCommGrpCat.{u} J K Z₀
      (adj₂.homEquiv cK cL h₂)
    have h2 := (𝟭 D).homEquiv_sheafPullbackConstantSheafHom_comp AddCommGrpCat.{u} K L Z₀ (𝟙 cL)
    rw [Category.comp_id] at h2
    exact (congrArg (sJ.homEquiv PJ ((pf₂ ⋙ pf₁).obj cL)) hlhs).trans
      ((h12.trans ((congrArg (Functor.whiskerLeft u₀.op) h2.symm).trans h1.symm)).trans
        (congrArg (sJ.homEquiv PJ ((pf₂ ⋙ pf₁).obj cL)) hrhs.symm))
  -- Step 2: Cancel `i₁.inv` and `i₂.inv` against `h₁`, `h₂`, and `i₁₂.hom`.
  have hi₁ : pb₂.map i₁.inv ≫ pb₂.map h₁ = 𝟙 (pb₂.obj cK) := by
    calc
      pb₂.map i₁.inv ≫ pb₂.map h₁ = pb₂.map (i₁.inv ≫ h₁) := (pb₂.map_comp i₁.inv h₁).symm
      _ = pb₂.map (i₁.inv ≫ i₁.hom) := by
        congr 2; exact (u₀.sheafPullbackConstantSheafIso_hom AddCommGrpCat.{u} J K Z₀).symm
      _ = 𝟙 (pb₂.obj cK) := by rw [i₁.inv_hom_id, pb₂.map_id]; rfl
  have hi₂ : i₂.inv ≫ h₂ = 𝟙 cL := by
    calc
      i₂.inv ≫ h₂ = i₂.inv ≫ i₂.hom := by
        congr 1; exact ((𝟭 D).sheafPullbackConstantSheafIso_hom AddCommGrpCat.{u} K L Z₀).symm
      _ = 𝟙 cL := i₂.inv_hom_id
  refine (cancel_mono i₁₂.hom).mp ?_
  calc
    ((i₂.inv ≫ pb₂.map i₁.inv) ≫ eL.hom.app cJ) ≫ i₁₂.hom
        = i₂.inv ≫ pb₂.map i₁.inv ≫ eL.hom.app cJ ≫ i₁₂.hom := by
      simp only [Category.assoc]
    _ = i₂.inv ≫ pb₂.map i₁.inv ≫ eL.hom.app cJ ≫ h₁₂ := by
      congr 3; exact u₀.sheafPullbackConstantSheafIso_hom AddCommGrpCat.{u} J L Z₀
    _ = i₂.inv ≫ (pb₂.map i₁.inv ≫ pb₂.map h₁) ≫ h₂ := by
      rw [hhom, Category.assoc]
    _ = i₂.inv ≫ h₂ := congrArg (i₂.inv ≫ ·) ((congrArg (· ≫ h₂) hi₁).trans (Category.id_comp h₂))
    _ = i₁₂.inv ≫ i₁₂.hom := hi₂.trans i₁₂.inv_hom_id.symm

/-- **Site-composition compatibility of Leray edge maps.** Under the definitional equality
`ε_{X,*} F = ε^{Nis}_{X,*} (π_{X,*} F)`, `zariskiToEtaleLerayEdge` factors as
`nisnevichToEtaleLerayEdge ∘ zariskiToNisnevichLerayEdge`. -/
theorem zariskiToEtaleLerayEdge_eq_comp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    zariskiToEtaleLerayEdge X F n = (nisnevichToEtaleLerayEdge X F n).comp
      (zariskiToNisnevichLerayEdge X
        ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj F) n) := by
  ext x
  let Z₀ := AddCommGrpCat.of (ULift.{u} ℤ)
  let J := Opens.grothendieckTopology X
  let K := X.smallNisnevichTopology
  let L := X.smallEtaleTopology
  let pb₁ := X.opensToEtale.sheafPullback AddCommGrpCat.{u} J K
  let pb₂ := (𝟭 X.Etale).sheafPullback AddCommGrpCat.{u} K L
  let pb₁₂ := X.opensToEtale.sheafPullback AddCommGrpCat.{u} J L
  let pf₁ := X.opensToEtale.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let pf₂ := (𝟭 X.Etale).sheafPushforwardContinuous AddCommGrpCat.{u} K L
  -- Step 1: Assemble exactness and additive instances for `pb₁`, `pb₂`, `pb₁₂`, and `pb₁ ⋙ pb₂`.
  have : pb₁.Additive := instAdditiveOpensToSmallNisnevichPullback X
  have : PreservesFiniteLimits pb₁ :=
    inferInstanceAs (PreservesFiniteLimits (X.opensToSmallNisnevichPullback AddCommGrpCat.{u}))
  have : PreservesFiniteColimits pb₁ := instPreservesFiniteColimitsOpensToSmallNisnevichPullback X
  have : pb₂.Additive := instAdditiveSmallNisnevichToEtalePullback X
  have : PreservesFiniteLimits pb₂ :=
    inferInstanceAs (PreservesFiniteLimits (X.smallNisnevichToEtalePullback AddCommGrpCat.{u}))
  have : PreservesFiniteColimits pb₂ := instPreservesFiniteColimitsSmallNisnevichToEtalePullback X
  have : pb₁₂.Additive := instAdditiveOpensToSmallEtalePullback X
  have : PreservesFiniteLimits pb₁₂ :=
    inferInstanceAs (PreservesFiniteLimits (X.opensToSmallEtalePullback AddCommGrpCat.{u}))
  have : PreservesFiniteColimits pb₁₂ := instPreservesFiniteColimitsOpensToSmallEtalePullback X
  have : (pb₁ ⋙ pb₂).Additive := { map_add := by intros; simp }
  have : PreservesFiniteLimits (pb₁ ⋙ pb₂) := comp_preservesFiniteLimits pb₁ pb₂
  have : PreservesFiniteColimits (pb₁ ⋙ pb₂) := comp_preservesFiniteColimits pb₁ pb₂
  -- Step 2: Transport along left-adjoint uniqueness and apply `Sheaf.H.lerayEdge_comp_apply`.
  let adj₁ : pb₁ ⊣ pf₁ := X.opensToEtale.sheafAdjunctionContinuous AddCommGrpCat.{u} J K
  let adj₂ : pb₂ ⊣ pf₂ := (𝟭 X.Etale).sheafAdjunctionContinuous AddCommGrpCat.{u} K L
  let adj₁₂ : pb₁₂ ⊣ (pf₂ ⋙ pf₁) := X.opensToEtale.sheafAdjunctionContinuous AddCommGrpCat.{u} J L
  let i₁ := X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J K Z₀
  let i₂ := (𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u} K L Z₀
  let i₁₂ := X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J L Z₀
  have hc := sheafPullbackConstantSheafIso_inv_comp_leftAdjointUniq
    (J := J) (K := K) (L := L) X.opensToEtale
  exact (lerayEdge_congr_leftAdjointUniq (adj₁.comp adj₂) adj₁₂
      (i₂.inv ≫ pb₂.map i₁.inv) i₁₂.inv hc F n x).symm.trans
    (Sheaf.H.lerayEdge_comp_apply adj₁ i₁.inv adj₂ i₂.inv F n x)

/-- Elementwise form of `zariskiToEtaleLerayEdge_eq_comp`, factoring `zariskiToEtaleLerayEdge`
through `zariskiToNisnevichLerayEdge` and `nisnevichToEtaleLerayEdge`. -/
@[grind =] lemma zariskiToEtaleLerayEdge_eq_comp_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (x : ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj F).H n) :
    zariskiToEtaleLerayEdge X F n x = nisnevichToEtaleLerayEdge X F n
      (zariskiToNisnevichLerayEdge X
        ((X.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj F) n x) :=
  DFunLike.congr_fun (zariskiToEtaleLerayEdge_eq_comp X F n) x

/-- Identifies `R^q ε_{X,*} F` with Zariski sheafification of `V ↦ H^q(ε_X(V), F)`. -/
def smallEtaleToOpensHigherDirectImageObjIsoSheafify
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    (X.opensToEtale.sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology q).obj F ≅
      (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (X.opensToEtale.op ⋙ F.cohomologyPresheaf q) :=
  X.opensToEtale.sheafHigherDirectImageObjIsoSheafify
    (Opens.grothendieckTopology X) X.smallEtaleTopology F q

/-- Identifies `R^q π_{X,*} F` with Nisnevich sheafification of `U ↦ H^q(U, F)`. -/
def smallEtaleToNisnevichHigherDirectImageObjIsoSheafify
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    ((𝟭 X.Etale).sheafHigherDirectImage AddCommGrpCat.{u}
      X.smallNisnevichTopology X.smallEtaleTopology q).obj F ≅
      (presheafToSheaf X.smallNisnevichTopology AddCommGrpCat.{u}).obj (F.cohomologyPresheaf q) :=
  (𝟭 X.Etale).sheafHigherDirectImageObjIsoSheafify X.smallNisnevichTopology X.smallEtaleTopology F q

/-- Identifies `R^q ε^{Nis}_{X,*} G` with Zariski sheafification of `V ↦ H^q_Nis(ε_X(V), G)`. -/
def smallNisnevichToOpensHigherDirectImageObjIsoSheafify
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (q : ℕ) :
    (X.opensToEtale.sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallNisnevichTopology q).obj G ≅
      (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (X.opensToEtale.op ⋙ G.cohomologyPresheaf q) :=
  X.opensToEtale.sheafHigherDirectImageObjIsoSheafify
    (Opens.grothendieckTopology X) X.smallNisnevichTopology G q

/-- If `R^{q+1} ε_{X,*} F = 0` for `q < n`, `zariskiToEtaleLerayEdge X F n` is bijective. -/
theorem zariskiToEtaleLerayEdge_bijective_of_isZero_higherDirectImage
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {n : ℕ}
    (hF : ∀ q < n, IsZero ((X.opensToEtale.sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology (q + 1)).obj F)) :
    Function.Bijective (zariskiToEtaleLerayEdge X F n) :=
  Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived
    (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv hF

/-- If `R^{q+1} ε_{X,*} F = 0` for `q + 1 < n`, `zariskiToEtaleLerayEdge X F n` is injective. -/
theorem zariskiToEtaleLerayEdge_injective_of_isZero_higherDirectImage
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {n : ℕ}
    (hF : ∀ q, q + 1 < n → IsZero ((X.opensToEtale.sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology (q + 1)).obj F)) :
    Function.Injective (zariskiToEtaleLerayEdge X F n) :=
  Sheaf.H.lerayEdge_injective_of_isZero_rightDerived
    (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv hF

/-- If `R^{q+1} π_{X,*} F = 0` for `q < n`, `nisnevichToEtaleLerayEdge X F n` is bijective. -/
theorem nisnevichToEtaleLerayEdge_bijective_of_isZero_higherDirectImage
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {n : ℕ}
    (hF : ∀ q < n, IsZero (((𝟭 X.Etale).sheafHigherDirectImage AddCommGrpCat.{u}
      X.smallNisnevichTopology X.smallEtaleTopology (q + 1)).obj F)) :
    Function.Bijective (nisnevichToEtaleLerayEdge X F n) :=
  Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived
    (X.smallNisnevichToEtaleAdjunction AddCommGrpCat.{u})
    ((𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv hF

/-- If `R^{q+1} π_{X,*} F = 0` for `q + 1 < n`, `nisnevichToEtaleLerayEdge X F n` is injective. -/
theorem nisnevichToEtaleLerayEdge_injective_of_isZero_higherDirectImage
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {n : ℕ}
    (hF : ∀ q, q + 1 < n → IsZero (((𝟭 X.Etale).sheafHigherDirectImage AddCommGrpCat.{u}
      X.smallNisnevichTopology X.smallEtaleTopology (q + 1)).obj F)) :
    Function.Injective (nisnevichToEtaleLerayEdge X F n) :=
  Sheaf.H.lerayEdge_injective_of_isZero_rightDerived
    (X.smallNisnevichToEtaleAdjunction AddCommGrpCat.{u})
    ((𝟭 X.Etale).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      X.smallNisnevichTopology X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv hF

/-- If `R^{q+1} ε^{Nis}_{X,*} G = 0` for `q < n`, `zariskiToNisnevichLerayEdge X G n` is
bijective. -/
theorem zariskiToNisnevichLerayEdge_bijective_of_isZero_higherDirectImage
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}} {n : ℕ}
    (hG : ∀ q < n, IsZero ((X.opensToEtale.sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallNisnevichTopology (q + 1)).obj G)) :
    Function.Bijective (zariskiToNisnevichLerayEdge X G n) :=
  Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived
    (X.opensToSmallNisnevichAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))).inv hG

/-- If `R^{q+1} ε^{Nis}_{X,*} G = 0` for `q + 1 < n`, `zariskiToNisnevichLerayEdge X G n` is
injective. -/
theorem zariskiToNisnevichLerayEdge_injective_of_isZero_higherDirectImage
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}} {n : ℕ}
    (hG : ∀ q, q + 1 < n → IsZero ((X.opensToEtale.sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallNisnevichTopology (q + 1)).obj G)) :
    Function.Injective (zariskiToNisnevichLerayEdge X G n) :=
  Sheaf.H.lerayEdge_injective_of_isZero_rightDerived
    (X.opensToSmallNisnevichAdjunction AddCommGrpCat.{u})
    (X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallNisnevichTopology (.of (ULift.{u} ℤ))).inv hG

end LerayComparison

/-! ### Local-ring Zariski acyclicity and degree-one separation -/

section DegreeOneSeparation

/-- For any local commutative ring `R`, the Zariski site `Opens (Spec R)` is a local site. -/
scoped instance instIsLocalSiteOpensSpec (R : Type u) [CommRing R] [IsLocalRing R] :
    (Opens.grothendieckTopology (Spec (.of R))).IsLocalSite where
  eq_top_of_mem S hS := by
    have hT : IsTerminal (⊤ : (Spec (.of R)).Opens) :=
      Limits.IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top) (fun _ _ ↦ Subsingleton.elim _ _)
    let e := terminalIsoIsTerminal hT
    rw [← Sieve.id_mem_iff_eq_top, ← e.hom_inv_id]
    apply S.downward_closed _ e.hom
    obtain ⟨U, f, hf, hx⟩ := hS (IsLocalRing.closedPoint R) (e.inv.le trivial)
    have hU : U = ⊤ := top_le_iff.mp fun p _ ↦
      (IsLocalRing.specializes_closedPoint p).mem_open U.isOpen hx
    subst hU
    rwa [Subsingleton.elim f e.inv] at hf

/-- Over `Spec R` for any local commutative ring `R`, every Zariski abelian sheaf `F` has vanishing
cohomology (`Subsingleton (F.H (n + 1))`) in all positive degrees. -/
scoped instance subsingleton_H_succ_opens_spec_of_isLocalRing (R : Type u) [CommRing R]
    [IsLocalRing R] (F : Sheaf (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u})
    (n : ℕ) : Subsingleton (F.H (n + 1)) :=
  have : (Sheaf.Γ (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u}).IsLeftAdjoint :=
    GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint.{u} _ AddCommGrpCat.{u}
  have : Projective ((constantSheaf (Opens.grothendieckTopology (Spec (.of R)))
      AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) :=
    (constantSheafΓAdj _ _).map_projective _ inferInstance
  Abelian.Ext.subsingleton_of_projective _ F n

/-- Over `Spec ℚ`, the degree-`1` Zariski-to-étale Leray edge map for `μ_2` is not surjective. -/
theorem not_surjective_zariskiToEtaleLerayEdge_one_mu_two_rat :
    ¬ Function.Surjective
      (zariskiToEtaleLerayEdge (Spec (.of ℚ)) ((Spec (.of ℚ)).smallEtaleMu 2) 1) := by
  intro hsurj
  have := subsingleton_H_succ_opens_spec_of_isLocalRing ℚ
    (((Spec (.of ℚ)).smallEtaleToOpensPushforward AddCommGrpCat.{0}).obj
      ((Spec (.of ℚ)).smallEtaleMu 2)) 0
  obtain ⟨x, y, hne⟩ := Scheme.nontrivial_H1_smallEtaleMu_two_spec_rat
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  exact hne (congrArg _ (Subsingleton.elim a b))

/-- Over `Spec ℚ`, the degree-`1` Nisnevich-to-étale Leray edge map for `μ_2` is not surjective. -/
theorem not_surjective_nisnevichToEtaleLerayEdge_one_mu_two_rat :
    ¬ Function.Surjective
      (nisnevichToEtaleLerayEdge (Spec (.of ℚ)) ((Spec (.of ℚ)).smallEtaleMu 2) 1) := by
  intro hsurj
  obtain ⟨x, y, hne⟩ := Scheme.nontrivial_H1_smallEtaleMu_two_spec_rat
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  exact hne (congrArg _ (Subsingleton.elim a b))

end DegreeOneSeparation

end

end PaperLib.AlgebraicGeometry.Cohomology
