module

public import PaperLib.AlgebraicTopology.CharacteristicClass.RelativeSteenrod
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.DyerLashof.QSZeroHomology
public import PaperLib.AlgebraicTopology.SingularHomology.MappingCone
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

import PaperLib.AlgebraicTopology.Cohomology.Reduced
import Mathlib.Algebra.Field.ZMod
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic

/-!
# Open-Pair Relative Cup Compatibilities and Cartan Formulas for Steenrod Squares

Develops small-singular-subcomplex Alexander--Whitney diagonal compatibilities for open pairs
$(U, V)$, proves module and pullback compatibilities for `TauCeti.TopCat.singularRelativeCup` and
`TauCeti.TopCat.singularRelativeCupPullback`, constructs `PaperLib.AlgebraicTopology.coneSubspace`
and its mapping-cone excision isomorphism, and proves the open-pair pullback Cartan formula,
open-pair cup Cartan formula, and top-degree square formula
$\mathrm{Sq}^p_p(a) = a \smile_{\mathrm{rel}} a$ under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.coneSubspace`: open-cone subspace
  $\{v_U\} \cup \mathrm{mkCyl}(I \times U) \subseteq \mathrm{C}_U$.

## Main results

- `PaperLib.AlgebraicTopology.singularRelativeCup_singularCup_left`,
  `PaperLib.AlgebraicTopology.modTwo_singularRelativeCup_cup_left_right`,
  `PaperLib.AlgebraicTopology.modTwo_singularRelativeCupPullback_cup`,
  `PaperLib.AlgebraicTopology.singularCup_singularCohomologyπ_eq_singularRelativeCup_right`,
  `PaperLib.AlgebraicTopology.modTwo_singularCohomologyMap_singularRelativeCup_left`: cup
  compatibilities and restrictions; `isOpen_coneSubspace`, `contractibleSpace_coneSubspace`,
  `isIso_singularHomologyMap_mkBase_coneSubspace`,
  `isIso_singularCohomologyMap_mkBase_coneSubspace`,
  `isIso_singularCohomologyMap_apex_coneSubspace`: mapping-cone excision;
  `relSq_open_cupPullback_cartan`, `relSq_open_cup_cartan`, `relSq_open_self`: Cartan and
  top-degree square formulas.

## References

- N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) 48 (1947),
  290–320.
- J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. 38 (1952), 720–726.
- N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50,
  Princeton University Press (1962).
- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 4.L.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology CategoryTheory Limits MonoidalCategory TauCeti

private abbrev R₂ : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
private abbrev R₀ : ModuleCat.{0} (ZMod 2) := 𝟙_ (ModuleCat.{0} (ZMod 2))
private def r2Inv : R₂ ⟶ R₂ ⊗ R₂ := (λ_ R₀).inv
private def r2Hom : R₂ ⊗ R₂ ⟶ R₂ := (λ_ R₀).hom
private abbrev subVal {X : Type*} [TopologicalSpace X] (U : Set X) := ContinuousMap.subtypeVal U
private abbrev coneObj {X : Type*} [TopologicalSpace X] (U : Set X) :=
  TopCat.of (MappingCone (subVal U))
private abbrev cylObj {X : Type*} [TopologicalSpace X] (U : Set X) :=
  TopCat.of (MappingCylinder (subVal U))
private abbrev fromCyl {X : Type*} [TopologicalSpace X] (U : Set X) :=
  MappingCone.fromMappingCylinder (subVal U)
private abbrev cohMap₀ {A B : TopCat.{0}} (f : A ⟶ B) (m : ℕ) :=
  TopCat.singularCohomologyMap (R := R₀) (k := ZMod 2) (M := R₀) f m
private abbrev cohMap₂ {A B : TopCat.{0}} (f : A ⟶ B) (m : ℕ) :=
  TopCat.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂) f m
private abbrev pairπ₂ (P : TopPair.{0}) (n : ℕ) := P.singularCohomologyπ R₂ (ZMod 2) R₂ n
private abbrev pairMap₂ {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) :=
  TopPair.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂) f n

private lemma mono_pi_of_epi_map (P : TopPair.{0}) (m : ℕ) [Epi (cohMap₂ P.map m)] :
    Mono (pairπ₂ P (m + 1)) := by
  have hδ : P.singularCohomologyδ R₂ (ZMod 2) R₂ m (m + 1) rfl = 0 := by
    rw [← cancel_epi (cohMap₂ P.map m),
      P.singularCohomologyMap_comp_singularCohomologyδ R₂ (ZMod 2) R₂ m (m + 1) rfl, comp_zero]
  exact (P.singularCohomology_exact_relative R₂ (ZMod 2) R₂ m (m + 1) rfl).mono_g hδ

private lemma top_singularCup_eq_gmul (X : TopCat.{0}) {p q : ℕ} (a : X.modTwoCohomology p)
    (b : X.modTwoCohomology q) :
    X.singularCup (ZMod 2) r2Inv r2Hom p q (p + q) rfl a b = GradedMonoid.GMul.mul a b := rfl

private lemma eqRec_singularCohomologyπ {P : TopPair.{0}} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (x : relModTwoCohomology P m₁) : pairπ₂ P m₂ (hm ▸ x) = hm ▸ pairπ₂ P m₁ x := by
  cases hm; rfl

private lemma eqRec_singularCohomologyMap_pair {P Q : TopPair.{0}} (f : P ⟶ Q) {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (x : relModTwoCohomology Q m₁) :
    pairMap₂ f m₂ (hm ▸ x) = hm ▸ pairMap₂ f m₁ x := by cases hm; rfl

/-! ### Part 1: Open-Pair Cup Compatibility -/

section SmallAW

open HomologicalComplex TauCeti.ChainComplex

universe w v u

private abbrev smPair {X : TopCat.{w}} (U V : Set X) : SSetPair.{w} :=
  (X.smallSingularSubcomplex ![U, V]).pair
private abbrev subInc {X : TopCat.{w}} (U V : Set X) (i : Fin 2) :
    TopCat.toSSet.obj (TopCat.of ↥(![U, V] i)) ⟶ TopCat.toSSet.obj X :=
  TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (![U, V] i)))
private abbrev toUnion {X : TopCat.{w}} (U V : Set X) :=
  TopCat.smallSingularSubcomplexPairToUnion U V
private def toSmallPairOfSub {X : TopCat.{w}} (U V : Set X) {A : Set X} {i : Fin 2}
    (h : A ⊆ ![U, V] i) : TopPair.toSSetPair.obj (TopPair.ofSubset A) ⟶ smPair U V :=
  SSetPair.homMk (TopCat.toSmallSingularSubcomplex ![U, V] h) (𝟙 (TopCat.toSSet.obj X))
    ((TopCat.toSmallSingularSubcomplex_ι ![U, V] h).trans (Category.comp_id _).symm)

section Preadditive
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

private abbrev topCh (X : TopCat.{w}) (R : C) := (TopCat.toSSet.obj X).chainComplex R
private abbrev subπ {X : TopCat.{w}} (S : Set X) (R : C) :=
  (TopPair.ofSubset S).singularChainComplexπ R
private abbrev smπ {X : TopCat.{w}} (U V : Set X) (A : C) := (smPair U V).chainComplexπ A
private abbrev spMap {P Q : SSetPair.{w}} (f : P ⟶ Q) (A : C) := SSetPair.chainComplexMap f A
private lemma smallChainComplexπ_union {X : TopCat.{w}} (U V : Set X) (T : C) :
    smπ U V T ≫ spMap (toUnion U V) T = subπ (U ∪ V) T := by
  dsimp only [smπ, smPair, spMap, toUnion, subπ, SSetPair.chainComplexMap]
  have h2 : SSet.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V).right T =
      𝟙 _ :=
    (congrArg (SSet.chainComplexMap · T)
      (TopCat.smallSingularSubcomplexPairToUnion_right U V)).trans
      (by dsimp only [SSet.chainComplexMap]; exact CategoryTheory.Functor.map_id _ _)
  exact (SSetPair.chainComplexπ_naturality T
    (TopCat.smallSingularSubcomplexPairToUnion U V)).symm.trans
    ((congrArg (· ≫ _) h2).trans (Category.id_comp _))
private lemma chainComplexMap_subtypeVal_comp_small_pi {X : TopCat.{w}} (U V : Set X) (T : C)
    {i : Fin 2} : SSet.chainComplexMap (subInc U V i) T ≫ smπ U V T = 0 := by
  dsimp only [subInc, smπ, smPair, SSet.chainComplexMap]
  erw [← TopCat.toSmallSingularSubcomplex_ι ![U, V] (subset_rfl : ![U, V] i ⊆ ![U, V] i),
    CategoryTheory.Functor.map_comp, Category.assoc,
    (X.smallSingularSubcomplex ![U, V]).pair.chainComplex_condition, comp_zero]
private lemma toSmallPairOfSub_chainComplexπ {X : TopCat.{w}} (U V : Set X) {A : Set X}
    {i : Fin 2} (h : A ⊆ ![U, V] i) (T : C) :
    subπ A T ≫ spMap (toSmallPairOfSub U V h) T = smπ U V T := by
  dsimp only [subπ, spMap, smπ, smPair]
  have h2 : SSet.chainComplexMap (toSmallPairOfSub U V h).right T = 𝟙 _ := by
    dsimp only [toSmallPairOfSub, SSet.chainComplexMap]; exact CategoryTheory.Functor.map_id _ _
  exact (SSetPair.chainComplexπ_naturality T (toSmallPairOfSub U V h)).symm.trans
    ((congrArg (· ≫ _) h2).trans (Category.id_comp _))

section Monoidal
variable [MonoidalCategory C] [MonoidalPreadditive C] {R S T : C} {X : TopCat.{w}} (U V : Set X)
private abbrev xAW {X : TopCat.{w}} {R S T : C} (u : T ⟶ R ⊗ S) :=
  X.alexanderWhitneyDiagonal u
private abbrev rAW {X : TopCat.{w}} (U V : Set X) {R S T : C} (u : T ⟶ R ⊗ S) :=
  TopCat.relativeAlexanderWhitneyDiagonal U V u
private lemma smallRightAW_cond (u : T ⟶ R ⊗ S) :
    SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι T ≫ xAW u ≫
      (topCh X R ◁ smπ U V S) = 0 :=
  TopCat.chainComplexMap_smallSingularSubcomplex_ι_comp_eq_zero ![U, V] _ fun i ↦ by
    dsimp only [xAW, topCh, smπ, smPair]
    erw [TopCat.alexanderWhitneyDiagonal_naturality_assoc, tensorHom_comp_whiskerLeft]
    change _ ≫ HomologicalComplex.tensorHom (SSet.chainComplexMap (subInc U V i) R)
      (SSet.chainComplexMap (subInc U V i) S ≫ smπ U V S) = 0
    rw [chainComplexMap_subtypeVal_comp_small_pi, HomologicalComplex.tensorHom_zero, comp_zero]
private def smallRightAW (u : T ⟶ R ⊗ S) :
    (smPair U V).chainComplex T ⟶ topCh X R ⊗ (smPair U V).chainComplex S :=
  (CokernelCofork.IsColimit.desc' ((smPair U V).isColimitCokernelCoforkChainComplex T)
    (xAW u ≫ (topCh X R ◁ smπ U V S)) (smallRightAW_cond U V u)).1
private lemma chainComplexπ_smallRightAW (u : T ⟶ R ⊗ S) :
    smπ U V T ≫ smallRightAW U V u = xAW u ≫ (topCh X R ◁ smπ U V S) :=
  (CokernelCofork.IsColimit.desc' ((smPair U V).isColimitCokernelCoforkChainComplex T) _ _).2
private lemma smallRightAW_naturality (u : T ⟶ R ⊗ S) :
    spMap (toUnion U V) T ≫ (TopPair.ofSubset (U ∪ V)).rightAlexanderWhitneyDiagonal u =
      smallRightAW U V u ≫ (𝟙 _ ⊗ₘ spMap (toUnion U V) S) := by
  refine (cancel_epi (smπ U V T)).1 ?_
  have h1 := (Category.assoc (smπ U V T) (spMap (toUnion U V) T) _).symm.trans <|
    (congrArg (· ≫ (TopPair.ofSubset (U ∪ V)).rightAlexanderWhitneyDiagonal u)
      (smallChainComplexπ_union U V T)).trans
      ((TopPair.ofSubset (U ∪ V)).singularChainComplexπ_rightAlexanderWhitneyDiagonal u)
  have hcomp := (congrArg ((topCh X R ◁ smπ U V S) ≫ ·)
    (id_tensorHom (topCh X R) (spMap (toUnion U V) S)).symm).trans <|
    (whiskerLeft_comp (topCh X R) (smπ U V S) (spMap (toUnion U V) S)).symm.trans
      (congrArg (topCh X R ◁ ·) (smallChainComplexπ_union U V S))
  have h2 := (Category.assoc (smπ U V T) (smallRightAW U V u) _).symm.trans <|
    (congrArg (· ≫ (𝟙 _ ⊗ₘ spMap (toUnion U V) S)) (chainComplexπ_smallRightAW U V u)).trans <|
      (Category.assoc _ _ _).trans (congrArg (xAW u ≫ ·) hcomp)
  exact h1.trans h2.symm
private lemma smallLeftAW_cond (u : T ⟶ R ⊗ S) :
    SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι T ≫ xAW u ≫
      (smπ U V R ▷ topCh X S) = 0 :=
  TopCat.chainComplexMap_smallSingularSubcomplex_ι_comp_eq_zero ![U, V] _ fun i ↦ by
    dsimp only [xAW, smπ, smPair, topCh]
    erw [TopCat.alexanderWhitneyDiagonal_naturality_assoc, tensorHom_comp_whiskerRight]
    change _ ≫ HomologicalComplex.tensorHom (SSet.chainComplexMap (subInc U V i) R ≫ smπ U V R)
      (SSet.chainComplexMap (subInc U V i) S) = 0
    rw [chainComplexMap_subtypeVal_comp_small_pi, HomologicalComplex.zero_tensorHom, comp_zero]
private def smallLeftAW (u : T ⟶ R ⊗ S) :
    (smPair U V).chainComplex T ⟶ (smPair U V).chainComplex R ⊗ topCh X S :=
  (CokernelCofork.IsColimit.desc' ((smPair U V).isColimitCokernelCoforkChainComplex T)
    (xAW u ≫ (smπ U V R ▷ topCh X S)) (smallLeftAW_cond U V u)).1
private lemma chainComplexπ_smallLeftAW (u : T ⟶ R ⊗ S) :
    smπ U V T ≫ smallLeftAW U V u = xAW u ≫ (smπ U V R ▷ topCh X S) :=
  (CokernelCofork.IsColimit.desc' ((smPair U V).isColimitCokernelCoforkChainComplex T) _ _).2
private lemma smallLeftAW_naturality (u : T ⟶ R ⊗ S) :
    spMap (toUnion U V) T ≫ (TopPair.ofSubset (U ∪ V)).alexanderWhitneyDiagonal u =
      smallLeftAW U V u ≫ (spMap (toUnion U V) R ⊗ₘ 𝟙 _) := by
  refine (cancel_epi (smπ U V T)).1 ?_
  have h1 := (Category.assoc (smπ U V T) (spMap (toUnion U V) T) _).symm.trans <|
    (congrArg (· ≫ (TopPair.ofSubset (U ∪ V)).alexanderWhitneyDiagonal u)
      (smallChainComplexπ_union U V T)).trans
      ((TopPair.ofSubset (U ∪ V)).singularChainComplexπ_alexanderWhitneyDiagonal u)
  have hcomp := (congrArg ((smπ U V R ▷ topCh X S) ≫ ·)
    (tensorHom_id (spMap (toUnion U V) R) (topCh X S)).symm).trans <|
    (comp_whiskerRight (smπ U V R) (spMap (toUnion U V) R) (topCh X S)).symm.trans
      (congrArg (· ▷ topCh X S) (smallChainComplexπ_union U V R))
  have h2 := (Category.assoc (smπ U V T) (smallLeftAW U V u) _).symm.trans <|
    (congrArg (· ≫ (spMap (toUnion U V) R ⊗ₘ 𝟙 _)) (chainComplexπ_smallLeftAW U V u)).trans <|
      (Category.assoc _ _ _).trans (congrArg (xAW u ≫ ·) hcomp)
  exact h1.trans h2.symm
private lemma smallRightAW_chainComplexMap_aw (hV : V ⊆ ![U, V] 1) (u : T ⟶ R ⊗ S) :
    spMap (toSmallPairOfSub U V hV) T ≫ rAW U V u =
      (TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u ≫ (subπ U R ⊗ₘ 𝟙 _) := by
  refine (cancel_epi (subπ V T)).1 ?_
  have hL := (Category.assoc (subπ V T) (spMap (toSmallPairOfSub U V hV) T) _).symm.trans <|
    (congrArg (· ≫ rAW U V u) (toSmallPairOfSub_chainComplexπ U V hV T)).trans
      (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V u)
  have hcomp := (congrArg ((topCh X R ◁ subπ V S) ≫ ·)
    (tensorHom_id (subπ U R) ((TopPair.ofSubset V).singularChainComplex S)).symm).trans
    (tensorHom_def' (subπ U R) (subπ V S)).symm
  have hR := (Category.assoc (subπ V T) ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u)
    _).symm.trans <| (congrArg (· ≫ (subπ U R ⊗ₘ 𝟙 _))
      ((TopPair.ofSubset V).singularChainComplexπ_rightAlexanderWhitneyDiagonal u)).trans <|
      (Category.assoc _ _ _).trans (congrArg (xAW u ≫ ·) hcomp)
  exact hL.trans hR.symm
private lemma smallLeftAW_chainComplexMap_aw (hU : U ⊆ ![U, V] 0) (u : T ⟶ R ⊗ S) :
    spMap (toSmallPairOfSub U V hU) T ≫ rAW U V u =
      (TopPair.ofSubset U).alexanderWhitneyDiagonal u ≫ (𝟙 _ ⊗ₘ subπ V S) := by
  refine (cancel_epi (subπ U T)).1 ?_
  have hL := (Category.assoc (subπ U T) (spMap (toSmallPairOfSub U V hU) T) _).symm.trans <|
    (congrArg (· ≫ rAW U V u) (toSmallPairOfSub_chainComplexπ U V hU T)).trans
      (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V u)
  have hcomp := (congrArg ((subπ U R ▷ topCh X S) ≫ ·)
    (id_tensorHom ((TopPair.ofSubset U).singularChainComplex R) (subπ V S)).symm).trans
    (tensorHom_def (subπ U R) (subπ V S)).symm
  have hR := (Category.assoc (subπ U T) ((TopPair.ofSubset U).alexanderWhitneyDiagonal u)
    _).symm.trans <| (congrArg (· ≫ (𝟙 _ ⊗ₘ subπ V S))
      ((TopPair.ofSubset U).singularChainComplexπ_alexanderWhitneyDiagonal u)).trans <|
      (Category.assoc _ _ _).trans (congrArg (xAW u ≫ ·) hcomp)
  exact hL.trans hR.symm
end Monoidal
end Preadditive

section Abelian
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] {k : Type*} [CommRing k] [Linear k C]
  [MonoidalLinear k C]
attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

private lemma smallRightAW_cupCochain_assoc
    {R₁ R₂ R₃ T₁₂ T₂₃ T M₁ M₂ M₃ M₁₂ M₂₃ L : C} {X : TopCat.{w}} (U V : Set X)
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (φ₁ : ((TopCat.toSSet.obj X).chainComplex R₁).X p ⟶ M₁)
    (φ₂ : ((TopPair.ofSubset U).singularChainComplex R₂).X q ⟶ M₂)
    (φ₃ : ((TopPair.ofSubset V).singularChainComplex R₃).X r ⟶ M₃) :
    cupCochain k (rAW U V u) μ m r n h
        (cupCochain k ((TopPair.ofSubset U).rightAlexanderWhitneyDiagonal u₁₂) μ₁₂ p q m h₁₂ φ₁ φ₂)
        φ₃ =
      cupCochain k (smallRightAW U V u') μ' p m' n h' φ₁
        (cupCochain k (rAW U V u₂₃) μ₂₃ q r m' h₂₃ φ₂ φ₃) := by
  refine (cancel_epi ((smπ U V T).f n)).1 ?_
  have hL1 := (cupCochain_naturality (k := k) (rAW U V u) μ (xAW u) (smπ U V T) (subπ U T₁₂)
    (subπ V R₃) (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V u) m r n h
    (cupCochain k ((TopPair.ofSubset U).rightAlexanderWhitneyDiagonal u₁₂) μ₁₂ p q m h₁₂ φ₁ φ₂)
    φ₃).symm
  have hL2 := TopPair.singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal (k := k)
    (TopPair.ofSubset U) u₁₂ μ₁₂ p q m h₁₂ φ₁ φ₂
  have hL3 := TopCat.cupCochain_alexanderWhitneyDiagonal_assoc (k := k) X hu hμ h₁₂ h h₂₃ h'
    φ₁ ((subπ U R₂).f q ≫ φ₂) ((subπ V R₃).f r ≫ φ₃)
  have hR1 := (cupCochain_naturality (k := k) (smallRightAW U V u') μ' (xAW u') (smπ U V T) (𝟙 _)
    (smπ U V T₂₃) (chainComplexπ_smallRightAW U V u') p m' n h' φ₁
    (cupCochain k (rAW U V u₂₃) μ₂₃ q r m' h₂₃ φ₂ φ₃)).symm
  have hR2 := (cupCochain_naturality (k := k) (rAW U V u₂₃) μ₂₃ (xAW u₂₃) (smπ U V T₂₃)
    (subπ U R₂) (subπ V R₃) (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V u₂₃)
    q r m' h₂₃ φ₂ φ₃).symm
  have hL := hL1.trans ((congrArg (fun z ↦ cupCochain k (xAW u) μ m r n h z
    ((subπ V R₃).f r ≫ φ₃)) hL2).trans hL3)
  have hR := hR1.trans (congrArg₂ (fun x y ↦ cupCochain k (xAW u') μ' p m' n h' x y)
    (by simp : HomologicalComplex.Hom.f (𝟙 ((TopCat.toSSet.obj X).chainComplex R₁)) p ≫ φ₁ = φ₁)
    hR2)
  exact hL.trans hR.symm
private lemma smallLeftAW_cupCochain_assoc
    {R₁ R₂ R₃ T₁₂ T₂₃ T M₁ M₂ M₃ M₁₂ M₂₃ L : C} {X : TopCat.{w}} (U V : Set X)
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (φ₁ : ((TopPair.ofSubset U).singularChainComplex R₁).X p ⟶ M₁)
    (φ₂ : ((TopPair.ofSubset V).singularChainComplex R₂).X q ⟶ M₂)
    (φ₃ : ((TopCat.toSSet.obj X).chainComplex R₃).X r ⟶ M₃) :
    cupCochain k (smallLeftAW U V u) μ m r n h
        (cupCochain k (rAW U V u₁₂) μ₁₂ p q m h₁₂ φ₁ φ₂) φ₃ =
      cupCochain k (rAW U V u') μ' p m' n h' φ₁
        (cupCochain k ((TopPair.ofSubset V).alexanderWhitneyDiagonal u₂₃) μ₂₃ q r m' h₂₃ φ₂ φ₃)
          := by
  refine (cancel_epi ((smπ U V T).f n)).1 ?_
  have hL1 := (cupCochain_naturality (k := k) (smallLeftAW U V u) μ (xAW u) (smπ U V T)
    (smπ U V T₁₂) (𝟙 _) (chainComplexπ_smallLeftAW U V u) m r n h
    (cupCochain k (rAW U V u₁₂) μ₁₂ p q m h₁₂ φ₁ φ₂) φ₃).symm
  have hL2 := (cupCochain_naturality (k := k) (rAW U V u₁₂) μ₁₂ (xAW u₁₂) (smπ U V T₁₂)
    (subπ U R₁) (subπ V R₂) (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V u₁₂)
    p q m h₁₂ φ₁ φ₂).symm
  have hL3 := TopCat.cupCochain_alexanderWhitneyDiagonal_assoc (k := k) X hu hμ h₁₂ h h₂₃ h'
    ((subπ U R₁).f p ≫ φ₁) ((subπ V R₂).f q ≫ φ₂) φ₃
  have h1id : HomologicalComplex.Hom.f (𝟙 ((TopCat.toSSet.obj X).chainComplex R₃)) r ≫ φ₃ =
      φ₃ := by simp only [HomologicalComplex.id_f, Category.id_comp]
  have hR1 := (cupCochain_naturality (k := k) (rAW U V u') μ' (xAW u') (smπ U V T) (subπ U R₁)
    (subπ V T₂₃) (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V u') p m' n h' φ₁
    (cupCochain k ((TopPair.ofSubset V).alexanderWhitneyDiagonal u₂₃) μ₂₃ q r m' h₂₃ φ₂ φ₃)).symm
  have hR2 := (cupCochain_naturality (k := k) ((TopPair.ofSubset V).alexanderWhitneyDiagonal u₂₃)
    μ₂₃ (xAW u₂₃) (subπ V T₂₃) (subπ V R₂) (𝟙 _)
    (TopPair.singularChainComplexπ_alexanderWhitneyDiagonal (TopPair.ofSubset V) u₂₃)
    q r m' h₂₃ φ₂ φ₃).symm
  have hL := hL1.trans ((congrArg₂ (fun x y ↦ cupCochain k (xAW u) μ m r n h x y) hL2 h1id).trans
    hL3)
  have hR := hR1.trans (congrArg (cupCochain k (xAW u') μ' p m' n h' ((subπ U R₁).f p ≫ φ₁))
    (hR2.trans (congrArg (cupCochain k (xAW u₂₃) μ₂₃ q r m' h₂₃ ((subπ V R₂).f q ≫ φ₂)) h1id)))
  exact hL.trans hR.symm
end Abelian
end SmallAW

section OpenCupCompatibility

open HomologicalComplex TauCeti.ChainComplex

universe w v u
attribute [local instance] hasFiniteCoproducts_of_hasCoproducts

private abbrev cohHMap {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    {k : Type*} [CommRing k] [Linear k C] {P Q : SSetPair.{w}} (f : P ⟶ Q) (R M : C) (n : ℕ) :=
  HomologicalComplex.homologyMap (SSetPair.cochainComplexMap (R := R) (k := k) (M := M) f) n
private lemma linearYoneda_id_homologyMap {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℕ) (k : Type*) [CommRing k] [Linear k C] (M : C) (p : ℕ)
    (x : (K.linearYonedaObj k M).homology p) :
    HomologicalComplex.homologyMap ((linearYonedaFunctor k M).map (𝟙 K).op) p x = x := by
  rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]; rfl
private lemma cup_homologyπ_iCycles_eq {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] {k : Type*} [CommRing k] [Linear k C]
    [MonoidalLinear k C] {K₁ K₂ K₃ K₁₂ K₂₃ K₄ : ChainComplex C ℕ} {M₁ M₂ M₃ M₁₂ M₂₃ L : C}
    {Δ₁₂ : K₁₂ ⟶ K₁ ⊗ K₂} {Δ₁ : K₄ ⟶ K₁₂ ⊗ K₃} {Δ₂ : K₂₃ ⟶ K₂ ⊗ K₃} {Δ₂' : K₄ ⟶ K₁ ⊗ K₂₃}
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (a : (K₁.linearYonedaObj k M₁).homology p) (b : (K₂.linearYonedaObj k M₂).homology q)
    (c : (K₃.linearYonedaObj k M₃).homology r)
    (hc : ∀ (φ₁ : K₁.X p ⟶ M₁) (φ₂ : K₂.X q ⟶ M₂) (φ₃ : K₃.X r ⟶ M₃),
      cupCochain k Δ₁ μ m r n h (cupCochain k Δ₁₂ μ₁₂ p q m h₁₂ φ₁ φ₂) φ₃ =
        cupCochain k Δ₂' μ' p m' n h' φ₁ (cupCochain k Δ₂ μ₂₃ q r m' h₂₃ φ₂ φ₃)) :
    cup k Δ₁ μ m r n h (cup k Δ₁₂ μ₁₂ p q m h₁₂ a b) c =
      cup k Δ₂' μ' p m' n h' a (cup k Δ₂ μ₂₃ q r m' h₂₃ b c) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ r c
  simp only [cup_homologyπ]; congr 1; apply HomologicalComplex.moduleCat_iCycles_injective
  simp only [iCycles_cupCycles]; exact hc _ _ _

/-- Associativity of the absolute cohomology action on the open-pair relative cup product:
`(x ⌣ u_rel) ⌣_{rel} v_rel = x ⌣ (u_rel ⌣_{rel} v_rel)`. -/
theorem singularRelativeCup_singularCup_left {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] [MonoidalCategory C] [MonoidalPreadditive C]
    {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
    {R₁ R₂ R₃ T₁₂ T₂₃ T M₁ M₂ M₃ M₁₂ M₂₃ L : C} {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (a : X.singularCohomology R₁ k M₁ p) (b : (TopPair.ofSubset U).singularCohomology R₂ k M₂ q)
    (c : (TopPair.ofSubset V).singularCohomology R₃ k M₃ r) :
    TopCat.singularRelativeCup k u μ U V hU hV m r n h
        ((TopPair.ofSubset U).singularCup k u₁₂ μ₁₂ p q m h₁₂ a b) c =
      (TopPair.ofSubset (U ∪ V)).singularCup k u' μ' p m' n h' a
        (TopCat.singularRelativeCup k u₂₃ μ₂₃ U V hU hV q r m' h₂₃ b c) := by
  let ι := TopCat.smallSingularSubcomplexPairToUnion U V
  have _ := TopCat.isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion
    T k L U V hU hV n
  apply (ModuleCat.mono_iff_injective (cohHMap ι T L n)).1 inferInstance
  dsimp only [cohHMap]
  rw [TopCat.homologyMap_cochainComplexMap_singularRelativeCup, TopPair.singularCup_def,
    TopPair.singularCup_def]
  have hnatR : cohHMap ι T L n (cup k ((TopPair.ofSubset (U ∪ V)).rightAlexanderWhitneyDiagonal u')
        μ' p m' n h' a (TopCat.singularRelativeCup k u₂₃ μ₂₃ U V hU hV q r m' h₂₃ b c)) =
      cup k (smallRightAW U V u') μ' p m' n h' a
        (cup k (TopCat.relativeAlexanderWhitneyDiagonal U V u₂₃) μ₂₃ q r m' h₂₃ b c) := by
    dsimp only [cohHMap]
    erw [← cup_naturality (k := k) _ μ' (smallRightAW U V u') (SSetPair.chainComplexMap ι T) (𝟙 _)
      (SSetPair.chainComplexMap ι T₂₃) (smallRightAW_naturality U V u') p m' n h',
      linearYoneda_id_homologyMap, TopCat.homologyMap_cochainComplexMap_singularRelativeCup]
  rw [show HomologicalComplex.homologyMap (SSetPair.cochainComplexMap ι) n _ = _ from hnatR]
  exact cup_homologyπ_iCycles_eq h₁₂ h h₂₃ h' a b c fun _ _ _ ↦
    smallRightAW_cupCochain_assoc U V hu hμ h₁₂ h h₂₃ h' _ _ _

private lemma singularRelativeCup_cup_right_assoc {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] [MonoidalCategory C] [MonoidalPreadditive C]
    {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
    {R₁ R₂ R₃ T₁₂ T₂₃ T M₁ M₂ M₃ M₁₂ M₂₃ L : C} {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (a : (TopPair.ofSubset U).singularCohomology R₁ k M₁ p)
    (b : (TopPair.ofSubset V).singularCohomology R₂ k M₂ q) (c : X.singularCohomology R₃ k M₃ r) :
    cup k ((TopPair.ofSubset (U ∪ V)).alexanderWhitneyDiagonal u) μ m r n h
        (TopCat.singularRelativeCup k u₁₂ μ₁₂ U V hU hV p q m h₁₂ a b) c =
      TopCat.singularRelativeCup k u' μ' U V hU hV p m' n h' a (cup k
        ((TopPair.ofSubset V).alexanderWhitneyDiagonal u₂₃) μ₂₃ q r m' h₂₃ b c) := by
  let ι := TopCat.smallSingularSubcomplexPairToUnion U V
  have _ := TopCat.isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion
    T k L U V hU hV n
  apply (ModuleCat.mono_iff_injective (cohHMap ι T L n)).1 inferInstance
  dsimp only [cohHMap]; rw [TopCat.homologyMap_cochainComplexMap_singularRelativeCup]
  have hnatL : HomologicalComplex.homologyMap (SSetPair.cochainComplexMap ι) n
      (cup k ((TopPair.ofSubset (U ∪ V)).alexanderWhitneyDiagonal u) μ m r n h
        (TopCat.singularRelativeCup k u₁₂ μ₁₂ U V hU hV p q m h₁₂ a b) c) =
      cup k (smallLeftAW U V u) μ m r n h
        (cup k (TopCat.relativeAlexanderWhitneyDiagonal U V u₁₂) μ₁₂ p q m h₁₂ a b) c := by
    have hc := (cup_naturality (k := k) ((TopPair.ofSubset (U ∪ V)).alexanderWhitneyDiagonal u) μ
      (smallLeftAW U V u) (SSetPair.chainComplexMap ι T) (SSetPair.chainComplexMap ι T₁₂) (𝟙 _)
      (smallLeftAW_naturality U V u) m r n h
      (TopCat.singularRelativeCup k u₁₂ μ₁₂ U V hU hV p q m h₁₂ a b) c).symm
    have hrel : HomologicalComplex.homologyMap ((linearYonedaFunctor k M₁₂).map
        (SSetPair.chainComplexMap ι T₁₂).op) m
        (TopCat.singularRelativeCup k u₁₂ μ₁₂ U V hU hV p q m h₁₂ a b) =
      cup k (TopCat.relativeAlexanderWhitneyDiagonal U V u₁₂) μ₁₂ p q m h₁₂ a b :=
      TopCat.homologyMap_cochainComplexMap_singularRelativeCup (k := k)
        u₁₂ μ₁₂ U V hU hV p q m h₁₂ a b
    have hid := linearYoneda_id_homologyMap ((TopCat.toSSet.obj X).chainComplex R₃) k M₃ r c
    exact hc.trans (congrArg₂ (fun x y ↦ cup k (smallLeftAW U V u) μ m r n h x y) hrel hid)
  rw [hnatL]; exact cup_homologyπ_iCycles_eq h₁₂ h h₂₃ h' a b c fun _ _ _ ↦
    smallLeftAW_cupCochain_assoc U V hu hμ h₁₂ h h₂₃ h' _ _ _
private lemma unit_inv_assoc {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ (λ_ (𝟙_ C)).inv := by
  simp only [unitors_inv_equal, triangle_assoc_comp_right_inv]
private lemma unit_hom_assoc {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    (λ_ (𝟙_ C)).hom ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom =
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙_ C) ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [← Category.assoc, triangle, unitors_equal]
private lemma modTwo_singularCup_comm (P : TopPair.{0}) {p q n : ℕ} (h : p + q = n)
    (a : P.fst.singularCohomology R₀ (ZMod 2) R₀ p)
    (b : P.singularCohomology R₀ (ZMod 2) R₀ q) :
    P.singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p q n h a b =
      cup (ZMod 2) (P.alexanderWhitneyDiagonal (λ_ R₀).inv) (λ_ R₀).hom q p n (by omega) b a := by
  have hneg (x : P.singularCohomology R₀ (ZMod 2) R₀ n) : (-1 : ℤ) • x = x := by
    rw [neg_smul, one_smul, neg_eq_iff_add_eq_zero, ← one_smul (ZMod 2) x, ← add_smul,
      one_add_one_eq_two, show (2 : ZMod 2) = 0 from by decide, zero_smul]
  have hz (m : ℕ) (x : P.singularCohomology R₀ (ZMod 2) R₀ n) : ((-1 : ℤ) ^ m) • x = x := by
    rcases neg_one_pow_eq_or ℤ m with hm | hm <;> simp [hm, hneg]
  rw [TopPair.singularCup_gradedComm (ZMod 2) P (u := (λ_ _).inv) (u' := (λ_ _).inv)
    (μ := (λ_ _).hom) (μ' := (λ_ _).hom)
    (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal])
    (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
      Category.comp_id]) h a b, hz]

/-- Graded-commutativity-free mod-$2$ module compatibility between `TopPair.singularCup` and
`TopCat.singularRelativeCup` on an open pair `(U, V)`:
`(x ⌣ u_rel) ⌣_{rel} (y ⌣ v_rel) = (x ⌣ y) ⌣ (u_rel ⌣_{rel} v_rel)`. -/
theorem modTwo_singularRelativeCup_cup_left_right {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    {p q r s n : ℕ} (hL : (p + q) + (r + s) = n) (hR : (p + r) + (q + s) = n)
    (x : X.modTwoCohomology p) (u_rel : relModTwoCohomology (TopPair.ofSubset U) q)
    (y : X.modTwoCohomology r) (v_rel : relModTwoCohomology (TopPair.ofSubset V) s) :
    TopCat.singularRelativeCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom U V hU hV (p + q) (r + s) n hL
        ((TopPair.ofSubset U).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl x u_rel)
        ((TopPair.ofSubset V).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom r s (r + s) rfl y v_rel) =
      (TopPair.ofSubset (U ∪ V)).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom (p + r) (q + s) n hR
        (X.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p r (p + r) rfl x y)
        (TopCat.singularRelativeCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom U V hU hV q s (q + s) rfl u_rel v_rel) := by
  let x' : X.singularCohomology R₀ (ZMod 2) R₀ p := x
  let u' : (TopPair.ofSubset U).singularCohomology R₀ (ZMod 2) R₀ q := u_rel
  let y' : X.singularCohomology R₀ (ZMod 2) R₀ r := y
  let v' : (TopPair.ofSubset V).singularCohomology R₀ (ZMod 2) R₀ s := v_rel
  erw [singularRelativeCup_singularCup_left (C := ModuleCat.{0} (ZMod 2)) (k := ZMod 2) hU hV
    unit_inv_assoc unit_hom_assoc rfl hL rfl (by omega) x' u' _,
    modTwo_singularCup_comm (TopPair.ofSubset V) rfl y' v',
    ← singularRelativeCup_cup_right_assoc (C := ModuleCat.{0} (ZMod 2)) (k := ZMod 2) hU hV
      unit_inv_assoc unit_hom_assoc rfl (by omega) (by omega) rfl u' v' y',
    ← modTwo_singularCup_comm (TopPair.ofSubset (U ∪ V)) (by omega : r + (q + s) = q + (r + s))
      y' _,
    ← TopPair.singularCup_assoc (ZMod 2) (TopPair.ofSubset (U ∪ V))
      unit_inv_assoc unit_hom_assoc rfl hR (by omega) (by omega) x' y' _]; rfl

/-- Mod-$2$ pullback cup compatibility for `TopCat.singularRelativeCupPullback` over a common base
space `B`: `(p₁^* a ⌣ u₁) ⌣_{pb} (p₂^* b ⌣ u₂) = g^* (a ⌣ b) ⌣ (u₁ ⌣_{pb} u₂)`. -/
theorem modTwo_singularRelativeCupPullback_cup
    {X Y₁ Y₂ B : TopCat.{0}} (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) (g : X ⟶ B)
    (p₁ : Y₁ ⟶ B) (p₂ : Y₂ ⟶ B) (hp₁ : f₁ ≫ p₁ = g) (hp₂ : f₂ ≫ p₂ = g)
    {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂)
    {p q r s n : ℕ} (hL : (p + q) + (r + s) = n) (hR : (p + r) + (q + s) = n)
    (a : B.modTwoCohomology p) (u₁ : relModTwoCohomology (TopPair.ofSubset A₁) q)
    (b : B.modTwoCohomology r) (u₂ : relModTwoCohomology (TopPair.ofSubset A₂) s) :
    TopCat.singularRelativeCupPullback (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom f₁ f₂ hA₁ hA₂ hZ (p + q) (r + s) n hL
        ((TopPair.ofSubset A₁).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl
          (TopCat.singularCohomologyMap p₁ p a) u₁)
        ((TopPair.ofSubset A₂).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom r s (r + s) rfl
          (TopCat.singularCohomologyMap p₂ r b) u₂) =
      (TopPair.ofSubset Z).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom (p + r) (q + s) n hR
        (TopCat.singularCohomologyMap g (p + r) (B.singularCup (ZMod 2)
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
          p r (p + r) rfl a b))
        (TopCat.singularRelativeCupPullback (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom f₁ f₂ hA₁ hA₂ hZ q s (q + s) rfl u₁ u₂) := by
  let u₀ := (λ_ R₀).inv; let μ₀ := (λ_ R₀).hom
  let hZ' : Set.MapsTo (𝟙 X) Z (f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) := Set.mapsTo_iff_subset_preimage.2 hZ
  rw [TopCat.singularRelativeCupPullback_apply, TopCat.singularRelativeCupPullback_apply]
  have pull_cup (Y : TopCat.{0}) (f : X ⟶ Y) (pY : Y ⟶ B) (hp : f ≫ pY = g) (A : Set Y) (d e : ℕ)
      (x : B.singularCohomology R₀ (ZMod 2) R₀ d) (u : (TopPair.ofSubset A).singularCohomology R₀
        (ZMod 2) R₀ e) : TopPair.singularCohomologyMap (TopPair.ofSubsetMap f
          (Set.mapsTo_preimage _ A)) (d + e) ((TopPair.ofSubset A).singularCup (ZMod 2) u₀ μ₀ d e
            (d + e) rfl (cohMap₀ pY d x) u) =
        (TopPair.ofSubset (f ⁻¹' A)).singularCup (ZMod 2) u₀ μ₀ d e (d + e) rfl (cohMap₀ g d x)
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f (Set.mapsTo_preimage _ A)) e u) :=
    (TopPair.singularCup_naturality (ZMod 2) (TopPair.ofSubsetMap f (Set.mapsTo_preimage _ A)) u₀
      μ₀ d e (d + e) rfl (cohMap₀ pY d x) u).symm.trans (congrArg (fun z ↦
        (TopPair.ofSubset (f ⁻¹' A)).singularCup (ZMod 2) u₀ μ₀ d e (d + e) rfl z _)
      ((congrArg (fun φ ↦ cohMap₀ φ d (cohMap₀ pY d x)) (TopPair.ofSubsetMap_fst f _)).trans <|
        (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp f pY d).symm x).trans <|
          congrArg (fun φ ↦ cohMap₀ φ d x) hp))
  have h1 : IsOpen ((↑) ⁻¹' (f₁ ⁻¹' A₁) : Set ↥(f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂)) :=
    (hA₁.preimage f₁.hom.continuous).preimage continuous_subtype_val
  have h2 : IsOpen ((↑) ⁻¹' (f₂ ⁻¹' A₂) : Set ↥(f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂)) :=
    (hA₂.preimage f₂.hom.continuous).preimage continuous_subtype_val
  erw [pull_cup Y₁ f₁ p₁ hp₁ A₁ p q a u₁, pull_cup Y₂ f₂ p₂ hp₂ A₂ r s b u₂,
    modTwo_singularRelativeCup_cup_left_right h1 h2 hL hR (cohMap₀ g p a) _ (cohMap₀ g r b) _,
    ← TopPair.singularCup_naturality (ZMod 2) (TopPair.ofSubsetMap (𝟙 X) hZ') u₀ μ₀ _ _ n hR,
    TopPair.ofSubsetMap_fst, ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id
      (R := R₀) (k := ZMod 2) (M := R₀) X (p + r)) _, TopCat.singularCup_naturality]

private lemma singularRelativeCup_restrict_eq {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] [MonoidalCategory C] [MonoidalPreadditive C] {k : Type*} [CommRing k]
    [Linear k C] [MonoidalLinear k C] {R S T M N L : C} {X : TopCat.{w}} {U V A : Set X}
    {i : Fin 2} (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (h : A ⊆ ![U, V] i) (hi : Set.MapsTo (𝟙 X) A (U ∪ V)) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    {p q n : ℕ} (hpq : p + q = n) (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) hi) n
        (TopCat.singularRelativeCup k u μ U V hU hV p q n hpq a b) =
      cohHMap (toSmallPairOfSub U V h) T L n
        (cup k (TopCat.relativeAlexanderWhitneyDiagonal U V u) μ p q n hpq a b) := by
  have hcomp : toSmallPairOfSub U V h ≫ toUnion U V =
      TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hi) := by
    refine MorphismProperty.Arrow.Hom.ext ?_ ?_
    · have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) :=
        ConcreteCategory.mono_of_injective _ Subtype.val_injective
      have : Mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V)))) :=
        Functor.map_mono TopCat.toSSet _
      refine (cancel_mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))))).1
        ?_
      rw [MorphismProperty.Comma.comp_left, TopCat.smallSingularSubcomplexPairToUnion_left]
      change (TopCat.toSmallSingularSubcomplex ![U, V] h ≫
        TopCat.smallSingularSubcomplexToUnion U V) ≫ _ = _
      erw [Category.assoc, TopCat.smallSingularSubcomplexToUnion_comp,
        TopCat.toSmallSingularSubcomplex_ι, TopPair.toSSetPair_map_left, ← Functor.map_comp]
      exact congrArg TopCat.toSSet.map (TopCat.ext fun x ↦
        (TopPair.ofSubsetMap_snd_apply (𝟙 X) hi x).symm)
    · refine (MorphismProperty.Comma.comp_right _ _).trans <|
        (congrArg (𝟙 _ ≫ ·) (TopCat.smallSingularSubcomplexPairToUnion_right U V)).trans <|
          (Category.comp_id _).trans ?_
      erw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst, TopCat.toSSet.map_id]; rfl
  rw [ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_eq _ n) _, ← hcomp,
    SSetPair.cochainComplexMap_comp, HomologicalComplex.homologyMap_comp,
    ConcreteCategory.comp_apply, TopCat.homologyMap_cochainComplexMap_singularRelativeCup]

/-- Restricting the open-pair relative cup product `a ⌣_{rel} b` to `(X, V)` yields the
absolute-relative cup product `π_U(a) ⌣ b`. -/
theorem singularCup_singularCohomologyπ_eq_singularRelativeCup_right
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
    [MonoidalPreadditive C] {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
    {R S T M N L : C} {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {p q n : ℕ} (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) Set.subset_union_right) n
        (TopCat.singularRelativeCup k u μ U V hU hV p q n h a b) =
      (TopPair.ofSubset V).singularCup k u μ p q n h
        ((TopPair.ofSubset U).singularCohomologyπ R k M p a) b := by
  have hVsub : V ⊆ ![U, V] 1 := fun _ hx ↦ hx
  have h1 := singularRelativeCup_restrict_eq hU hV (i := 1) hVsub Set.subset_union_right u μ h a b
  have h2 := cup_naturality (k := k) (rAW U V u) μ
    ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u)
    (SSetPair.chainComplexMap (toSmallPairOfSub U V hVsub) T)
    ((TopPair.ofSubset U).singularChainComplexπ R) (𝟙 _)
    (smallRightAW_chainComplexMap_aw U V hVsub u) p q n h a b
  exact h1.trans (((congrArg (cup k ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u) μ p q
    n h _) (linearYoneda_id_homologyMap _ k N q b).symm).trans h2).symm.trans
    (by rw [TopPair.singularCup_def]; rfl))

/-- Mod-$2$ left restriction of the open-pair relative cup product `a ⌣_{rel} b` to `(X, U)` yields
the absolute-relative cup product `π_V(b) ⌣ a`. -/
theorem modTwo_singularCohomologyMap_singularRelativeCup_left {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    {p q n : ℕ} (h : p + q = n) (a : relModTwoCohomology (TopPair.ofSubset U) p)
    (b : relModTwoCohomology (TopPair.ofSubset V) q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) Set.subset_union_left) n
        (TopCat.singularRelativeCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom U V hU hV p q n h a b) =
      (TopPair.ofSubset U).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom q p n (by omega)
        ((TopPair.ofSubset V).singularCohomologyπ (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
          (ModuleCat.of (ZMod 2) (ZMod 2)) q b) a := by
  have hUsub : U ⊆ ![U, V] 0 := fun _ hx ↦ hx
  have h1 := singularRelativeCup_restrict_eq hU hV (i := 0) hUsub Set.subset_union_left
    (λ_ R₀).inv (λ_ R₀).hom h a b
  have h2 := cup_naturality (k := ZMod 2) (rAW U V (λ_ R₀).inv) (λ_ R₀).hom
    ((TopPair.ofSubset U).alexanderWhitneyDiagonal (λ_ R₀).inv)
    (SSetPair.chainComplexMap (toSmallPairOfSub U V hUsub) R₀) (𝟙 _)
    ((TopPair.ofSubset V).singularChainComplexπ R₀)
    (smallLeftAW_chainComplexMap_aw U V hUsub (λ_ R₀).inv) p q n h a b
  exact h1.trans (((congrArg (fun z ↦ cup (ZMod 2) ((TopPair.ofSubset U).alexanderWhitneyDiagonal
    (λ_ R₀).inv) (λ_ R₀).hom p q n h z _) (linearYoneda_id_homologyMap _ (ZMod 2) R₀ p
      a).symm).trans h2).symm.trans (modTwo_singularCup_comm (TopPair.ofSubset U)
    (by omega : q + p = n) _ a).symm)

end OpenCupCompatibility

/-! #### Open-Cone Subspace and Mapping-Cone Excision Equivalence -/

section OpenConeSubspace

universe w u v

/-- Open-cone subspace $\{v_U\} \cup \mathrm{mkCyl}(I \times U) \subseteq \mathrm{C}_U$ of the
mapping cone of $U \hookrightarrow X$. -/
def coneSubspace {X : Type w} [TopologicalSpace X] (U : Set X) :
    Set (MappingCone (ContinuousMap.subtypeVal U)) :=
  {MappingCone.apex (ContinuousMap.subtypeVal U)} ∪
    Set.range (MappingCone.mkCyl (ContinuousMap.subtypeVal U))

/-- Characterization of when `MappingCone.mkBase` lands in `coneSubspace U`. -/
@[simp] lemma mkBase_mem_coneSubspace_iff {X : Type w} [TopologicalSpace X] (U : Set X) {x : X} :
    MappingCone.mkBase (ContinuousMap.subtypeVal U) x ∈ coneSubspace U ↔ x ∈ U := by
  refine ⟨?_, fun hx ↦ Or.inr ⟨(1, ⟨x, hx⟩), MappingCone.mkCyl_one _⟩⟩
  rintro (h | ⟨⟨_, u⟩, hu⟩)
  · exact False.elim (MappingCone.mkBase_ne_apex x (Set.mem_singleton_iff.1 h))
  · obtain ⟨_, rfl⟩ := MappingCone.mkCyl_eq_mkBase_iff.1 hu; exact u.2

/-- Base inclusion `MappingCone.mkBase` maps `U` into `coneSubspace U`. -/
lemma mapsTo_mkBase_coneSubspace {X : Type w} [TopologicalSpace X] (U : Set X) :
    Set.MapsTo (TopCat.ofHom (MappingCone.mkBase (ContinuousMap.subtypeVal U))) U
      (coneSubspace U) := fun _ hx ↦ by
  rw [TopCat.ofHom_apply, mkBase_mem_coneSubspace_iff]; exact hx

/-- For open $U \subseteq X$, `coneSubspace U` is open in $\mathrm{C}_U$. -/
theorem isOpen_coneSubspace {X : Type w} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    IsOpen (coneSubspace U) := by
  rw [MappingCone.isOpen_iff_preimages]
  exact ⟨by rw [show MappingCone.mkCyl _ ⁻¹' coneSubspace U = Set.univ from
      Set.eq_univ_iff_forall.2 fun p ↦ Or.inr ⟨p, rfl⟩]; exact isOpen_univ,
    by rw [show MappingCone.mkBase _ ⁻¹' coneSubspace U = U from
      Set.ext fun _ ↦ mkBase_mem_coneSubspace_iff U]; exact hU⟩

section PrivateHelpers
variable {X : Type w} [TopologicalSpace X]
private abbrev cylCone (U : Set X) : Set (cylObj U) := fromCyl U ⁻¹' coneSubspace U
private abbrev cylLower (U : Set X) : Set (cylObj U) :=
  fromCyl U ⁻¹' MappingCone.lowerClosedSet (subVal U)
private lemma apex_mem_coneSubspace (U : Set X) :
    MappingCone.apex (subVal U) ∈ coneSubspace U := Or.inl rfl
private lemma mkCyl_mem_coneSubspace (U : Set X) (p : unitInterval × U) :
    MappingCone.mkCyl (subVal U) p ∈ coneSubspace U := Or.inr ⟨p, rfl⟩

private lemma isQuotientMap_coneSubspace {U : Set X} (hU : IsOpen U) :
    Topology.IsQuotientMap (Sum.elim (fun _ : Unit ↦ (⟨MappingCone.apex (subVal U),
        apex_mem_coneSubspace U⟩ : coneSubspace U))
      (fun p : unitInterval × U ↦ (⟨MappingCone.mkCyl (subVal U) p,
        mkCyl_mem_coneSubspace U p⟩ : coneSubspace U))) := by
  let i := subVal U
  let q₁ : unitInterval × U → coneSubspace U := fun p ↦ ⟨MappingCone.mkCyl i p, Or.inr ⟨p, rfl⟩⟩
  refine (Topology.isQuotientMap_iff _).2 ⟨Topology.isCoinducing_iff.2 fun W ↦ ⟨fun hW ↦ ?_,
    fun hW ↦ hW.preimage (continuous_sum_dom.2 ⟨continuous_const,
      (MappingCone.mkCyl i).continuous.subtype_mk _⟩)⟩, ?_⟩
  · have h1 : IsOpen (q₁ ⁻¹' W) := (isOpen_sum_iff.1 hW).2
    have himg : IsOpen (Subtype.val '' W : Set (MappingCone i)) := by
      rw [MappingCone.isOpen_iff_preimages]
      refine ⟨by rw [show MappingCone.mkCyl i ⁻¹' (Subtype.val '' W) = q₁ ⁻¹' W from
          Set.ext fun p ↦ Subtype.val_injective.mem_set_image (a := q₁ p)]; exact h1, ?_⟩
      rw [show MappingCone.mkBase i ⁻¹' (Subtype.val '' W) = Subtype.val ''
          ((fun u : U ↦ (1, u)) ⁻¹' (q₁ ⁻¹' W)) from Set.ext fun x ↦ ⟨fun ⟨z, hzW, hzx⟩ ↦
        have hxU := (mkBase_mem_coneSubspace_iff U).1 (hzx ▸ z.2)
        ⟨⟨x, hxU⟩, by change q₁ (1, ⟨x, hxU⟩) ∈ W; rw [show q₁ (1, ⟨x, hxU⟩) = z from
          Subtype.ext <| (MappingCone.mkCyl_one (⟨x, hxU⟩ : U)).trans hzx.symm]; exact hzW, rfl⟩,
        fun ⟨u, hu, hux⟩ ↦ ⟨q₁ (1, u), hu, (MappingCone.mkCyl_one u).trans
          (show MappingCone.mkBase i (i u) = _ from congrArg (MappingCone.mkBase i) hux)⟩⟩]
      exact hU.isOpenMap_subtype_val _ (h1.preimage (continuous_const.prodMk continuous_id))
    rw [← Subtype.val_injective.preimage_image W]; exact himg.preimage continuous_subtype_val
  · rintro ⟨z, hz | ⟨p, rfl⟩⟩
    exacts [⟨Sum.inl (), Subtype.ext (Set.mem_singleton_iff.1 hz).symm⟩, ⟨Sum.inr p, rfl⟩]
end PrivateHelpers

/-- For open $U \subseteq X$, `coneSubspace U` is contractible. -/
theorem contractibleSpace_coneSubspace {X : Type w} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) :
    ContractibleSpace (coneSubspace U) := by
  classical
  let i := subVal U; let v₀ : coneSubspace U := ⟨MappingCone.apex i, apex_mem_coneSubspace U⟩
  let f : unitInterval × coneSubspace U → coneSubspace U := fun ⟨s, z⟩ ↦
    if h : ∃ p : unitInterval × U, MappingCone.mkCyl i p = z.1 then
      ⟨MappingCone.mkCyl i (Set.Icc.convexComb h.choose.1 0 s, h.choose.2),
        mkCyl_mem_coneSubspace U _⟩ else v₀
  have hf_apex (s) : f (s, v₀) = v₀ := by
    dsimp only [f]; split_ifs with h
    · exact Subtype.ext <| by dsimp; rw [(MappingCone.mkCyl_eq_apex_iff (t := h.choose.1)
        (x := h.choose.2)).1 h.choose_spec, Set.Icc.convexComb_eq, MappingCone.mkCyl_zero]
    · rfl
  have hf_cyl (s : unitInterval) (p : unitInterval × U) :
      f (s, ⟨MappingCone.mkCyl i p, mkCyl_mem_coneSubspace U p⟩) =
        ⟨MappingCone.mkCyl i (Set.Icc.convexComb p.1 0 s, p.2), mkCyl_mem_coneSubspace U _⟩ := by
    dsimp only [f]; split_ifs with h
    · apply Subtype.ext; dsimp only
      rcases (MappingCone.mkCyl_eq_mkCyl_iff (s := h.choose.1) (x := h.choose.2) (t := p.1)
          (x' := p.2)).1 h.choose_spec with ⟨ht, hp⟩ | ⟨h0, h0'⟩ | ⟨ht, h1, hp⟩
      · rw [show h.choose.1 = p.1 from ht, show h.choose.2 = p.2 from hp]
      · rw [show h.choose.1 = 0 from h0, h0', Set.Icc.convexComb_eq]; simp [MappingCone.mkCyl_zero]
      · rw [show h.choose.1 = 1 from ht, h1, show h.choose.2 = p.2 from Subtype.ext hp]
    · exact False.elim (h ⟨p, rfl⟩)
  have hcont : Continuous f := by
    refine (isQuotientMap_coneSubspace hU).continuous_lift_prod_right ?_
    rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
    exact ⟨continuous_const.congr fun q ↦ (hf_apex q.1).symm,
      (((MappingCone.mkCyl i).continuous.comp ((Set.Icc.continuous_convexComb_prod.comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_const.prodMk
          continuous_fst))).prodMk (continuous_snd.comp continuous_snd))).subtype_mk _).congr
        fun q ↦ (hf_cyl q.1 q.2).symm⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨v₀, ⟨{
    toFun := f, continuous_toFun := hcont
    map_zero_left := fun ⟨_, hz⟩ ↦ hz.elim (fun h ↦ (Set.mem_singleton_iff.1 h) ▸ hf_apex 0)
      fun ⟨p, hp⟩ ↦ hp ▸ (hf_cyl 0 p).trans (Subtype.ext <| by dsimp; rw [Set.Icc.convexComb_zero])
    map_one_left := fun ⟨_, hz⟩ ↦ hz.elim (fun h ↦ (Set.mem_singleton_iff.1 h) ▸ hf_apex 1)
      fun ⟨p, hp⟩ ↦ hp ▸ (hf_cyl 1 p).trans (Subtype.ext <| by
        dsimp; rw [Set.Icc.convexComb_one, MappingCone.mkCyl_zero]) }⟩⟩

section PrivateHelpers2
variable {X : Type w} [TopologicalSpace X]

private def cylDeformMap (U : Set X) (t : unitInterval) :
    C(MappingCylinder (subVal U), MappingCylinder (subVal U)) :=
  MappingCylinder.lift ⟨fun q ↦ MappingCylinder.mkCyl (subVal U) (Set.Icc.convexComb q.1 1 t, q.2),
    (MappingCylinder.mkCyl (subVal U)).continuous.comp ((Set.Icc.continuous_convexComb_prod.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).prodMk continuous_snd)⟩
    (MappingCylinder.mkBase (subVal U)) fun _ ↦ by
      simp only [subVal, Set.Icc.convexComb_eq, MappingCylinder.mkCyl_one, ContinuousMap.coe_mk,
        ContinuousMap.subtypeVal_apply]

private def cylSubspaceProj (U : Set X) : ↥(cylCone U) → U := fun ⟨m₁, hm⟩ ↦
  ⟨MappingCylinder.proj (subVal U) m₁, by
    revert hm; induction m₁ using MappingCylinder.ind with
    | cyl p => intro _; rw [MappingCylinder.proj_mkCyl]; exact p.2.2
    | base x =>
      intro hm; change fromCyl U (MappingCylinder.mkBase (subVal U) x) ∈ coneSubspace U at hm
      rw [MappingCone.fromMappingCylinder_mkBase, mkBase_mem_coneSubspace_iff] at hm
      rwa [MappingCylinder.proj_mkBase]⟩

private def cylSubspaceHomotopyEquiv (U : Set X) : ContinuousMap.HomotopyEquiv U ↥(cylCone U) :=
  let i := subVal U
  let toF : C(U, cylCone U) := ⟨fun u ↦ ⟨MappingCylinder.mkBase i u.1,
    show fromCyl U (MappingCylinder.mkBase i u.1) ∈ coneSubspace U by
      rw [MappingCone.fromMappingCylinder_mkBase, mkBase_mem_coneSubspace_iff]; exact u.2⟩,
    ((MappingCylinder.mkBase i).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let invF : C(cylCone U, U) := ⟨cylSubspaceProj U,
    ((MappingCylinder.proj i).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hmem (t : unitInterval) {m : MappingCylinder i} (hm : m ∈ cylCone U) :
      cylDeformMap U t m ∈ cylCone U := by
    revert hm; induction m using MappingCylinder.ind with
    | cyl _ =>
      intro _; dsimp only [cylDeformMap]; rw [Set.mem_preimage, MappingCylinder.lift_mkCyl]
      dsimp; rw [MappingCone.fromMappingCylinder_mkCyl]; exact Or.inr ⟨_, rfl⟩
    | base _ => intro hm; rw [cylDeformMap, MappingCylinder.lift_mkBase]; exact hm
  have hcont : Continuous fun p : unitInterval × MappingCylinder i ↦ cylDeformMap U p.1 p.2 := by
    rw [MappingCylinder.continuous_prod_iff]
    refine ⟨?_, ?_⟩
    · rw [show (fun q : unitInterval × (unitInterval × U) ↦ cylDeformMap U q.1
          (MappingCylinder.mkCyl i q.2)) = fun q ↦ MappingCylinder.mkCyl i
          (Set.Icc.convexComb q.2.1 1 q.1, q.2.2) from funext fun q ↦ MappingCylinder.lift_mkCyl ..]
      exact (MappingCylinder.mkCyl i).continuous.comp ((Set.Icc.continuous_convexComb_prod.comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_const.prodMk
          continuous_fst))).prodMk (continuous_snd.comp continuous_snd))
    · rw [show (fun q : unitInterval × X ↦ cylDeformMap U q.1 (MappingCylinder.mkBase i q.2)) =
          fun q ↦ MappingCylinder.mkBase i q.2 from funext fun q ↦ MappingCylinder.lift_mkBase ..]
      exact (MappingCylinder.mkBase i).continuous.comp continuous_snd
  { toFun := toF, invFun := invF
    left_inv := ⟨ContinuousMap.Homotopy.symm ⟨⟨fun p ↦ p.2, continuous_snd⟩, fun _ ↦ rfl,
      fun u ↦ Subtype.ext (MappingCylinder.proj_mkBase u.1).symm⟩⟩
    right_inv := ⟨ContinuousMap.Homotopy.symm
      { toFun := fun p ↦ ⟨cylDeformMap U p.1 p.2.1, hmem p.1 p.2.2⟩
        continuous_toFun := (hcont.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left m := Subtype.ext <| by
          obtain ⟨m₁, _⟩ := m; change cylDeformMap U 0 m₁ = m₁
          induction m₁ using MappingCylinder.ind with
          | cyl _ =>
            rw [cylDeformMap, MappingCylinder.lift_mkCyl, ContinuousMap.coe_mk,
              Set.Icc.convexComb_zero]
          | base _ => rw [cylDeformMap, MappingCylinder.lift_mkBase]
        map_one_left m := Subtype.ext <| by
          obtain ⟨m₁, hm₁⟩ := m
          change cylDeformMap U 1 m₁ = MappingCylinder.mkBase i (cylSubspaceProj U ⟨m₁, hm₁⟩).1
          revert hm₁; induction m₁ using MappingCylinder.ind with
          | cyl q =>
            intro _; rw [cylDeformMap, MappingCylinder.lift_mkCyl, ContinuousMap.coe_mk,
              Set.Icc.convexComb_one, MappingCylinder.mkCyl_one]
            change _ = MappingCylinder.mkBase i (MappingCylinder.proj i
              (MappingCylinder.mkCyl i q)); rw [MappingCylinder.proj_mkCyl]
          | base _ =>
            intro _; rw [cylDeformMap, MappingCylinder.lift_mkBase]; dsimp only [cylSubspaceProj]
            rw [MappingCylinder.proj_mkBase] }⟩ }

private def mkBaseCylPair (U : Set X) : TopPair.ofSubset (X := TopCat.of X) U ⟶
    TopPair.ofSubset (X := cylObj U) (cylCone U) :=
  TopPair.ofSubsetMap (TopCat.ofHom (MappingCylinder.mkBase (subVal U))) fun _ hx ↦ by
    rw [Set.mem_preimage, TopCat.ofHom_apply, MappingCone.fromMappingCylinder_mkBase,
      mkBase_mem_coneSubspace_iff]; exact hx

private lemma mkBaseCylPair_fst (U : Set X) : TopPair.Hom.fst (mkBaseCylPair U) =
    TopCat.ofHom (MappingCylinder.homotopyEquiv (subVal U)).symm.toFun := by
  rw [show TopPair.Hom.fst (mkBaseCylPair U) = TopCat.ofHom (MappingCylinder.mkBase (subVal U)) from
    TopPair.ofSubsetMap_fst _ _]
  congr 1; ext y; exact (MappingCylinder.homotopyEquiv_symm_apply y).symm

private lemma mkBaseCylPair_snd (U : Set X) :
    TopPair.Hom.snd (mkBaseCylPair U) = TopCat.ofHom (cylSubspaceHomotopyEquiv U).toFun :=
  TopCat.ext fun x ↦ Subtype.ext <| (TopPair.ofSubsetMap_snd_apply _ _ x).trans rfl

private def fromCylConePair (U : Set X) : TopPair.ofSubset (X := cylObj U) (cylCone U) ⟶
    TopPair.ofSubset (X := coneObj U) (coneSubspace U) :=
  TopPair.ofSubsetMap (TopCat.ofHom (fromCyl U)) (Set.mapsTo_preimage _ _)

private lemma mkBase_coneSubspace_eq_comp (U : Set X) :
    TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.mkBase (subVal U)))
      (mapsTo_mkBase_coneSubspace U) = mkBaseCylPair U ≫ fromCylConePair U :=
  (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by
    rw [← TopCat.ofHom_comp]; congr 1; exact MappingCone.fromMappingCylinder_comp_mkBase)).symm

private lemma closure_lowerClosedSet_subset_coneSubspace {U : Set X} (hU : IsOpen U) :
    closure (MappingCone.lowerClosedSet (subVal U) : Set (coneObj U)) ⊆
      interior (coneSubspace U : Set (coneObj U)) := by
  rw [(MappingCone.isClosed_lowerClosedSet _).closure_eq, (isOpen_coneSubspace hU).interior_eq]
  refine (MappingCone.lowerClosedSet_subset_upperConeSet _).trans ?_
  rw [MappingCone.upperConeSet_def]; rintro z (hz | ⟨t, x, _, rfl⟩)
  exacts [Or.inl hz, Or.inr ⟨(t, x), rfl⟩]

private lemma closure_cylLower_subset_coneSubspace {U : Set X} (hU : IsOpen U) :
    closure (cylLower U) ⊆ interior (cylCone U) := by
  rw [((MappingCone.isClosed_lowerClosedSet (subVal U)).preimage (fromCyl U).continuous).closure_eq,
    ((isOpen_coneSubspace hU).preimage (fromCyl U).continuous).interior_eq]
  exact Set.preimage_mono <| ((MappingCone.isClosed_lowerClosedSet (subVal U)).closure_eq ▸
    (isOpen_coneSubspace hU).interior_eq ▸ closure_lowerClosedSet_subset_coneSubspace hU)

private def fromCylExcisionInter (U : Set X) :
    TopPair.interPair (X := cylObj U) (cylLower U)ᶜ (cylCone U) ⟶ TopPair.interPair
      (X := coneObj U) (MappingCone.lowerClosedSet (subVal U))ᶜ (coneSubspace U) :=
  TopPair.interPairMap (TopCat.ofHom (fromCyl U)) (fun _ h ↦ h) (fun _ h ↦ h)

private lemma isIso_fromCylExcisionInter (U : Set X) : IsIso (fromCylExcisionInter U) := by
  let i := subVal U; let g := TopCat.ofHom (fromCyl U)
  have hfst : IsIso (TopPair.Hom.fst (fromCylExcisionInter U)) := by
    rw [TopCat.isIso_iff_isHomeomorph, show ⇑(TopPair.Hom.fst (fromCylExcisionInter U)) =
      fun m : ((cylLower U)ᶜ : Set _) ↦ (⟨fromCyl U m.1, m.2⟩ :
        ((MappingCone.lowerClosedSet i)ᶜ : Set _)) from
      funext fun x ↦ Subtype.ext (TopPair.interPairMap_fst_apply g _ _ x)]
    exact MappingCone.isHomeomorph_fromMappingCylinder_compl_lowerClosedSet i
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd (fromCylExcisionInter U) fun z ↦ by
    obtain ⟨m, hm⟩ := (TopCat.epi_iff_surjective (TopPair.Hom.fst (fromCylExcisionInter U))).1
      inferInstance z.1
    have hm1 : fromCyl U m.1 = z.1.1 :=
      (TopPair.interPairMap_fst_apply g _ _ m).symm.trans (congrArg Subtype.val hm)
    have hmS : m ∈ Subtype.val ⁻¹' cylCone U := by
      change fromCyl U m.1 ∈ coneSubspace U; rw [hm1]; exact z.2
    exact ⟨⟨m, hmS⟩, Subtype.ext (Subtype.ext
      ((TopPair.interPairMap_snd_apply g _ _ ⟨m, hmS⟩).trans hm1))⟩

private abbrev excCone (U : Set X) := TopPair.excisionMap (X := coneObj U)
  (MappingCone.lowerClosedSet (subVal U))ᶜ (coneSubspace U)
private abbrev excCyl (U : Set X) := TopPair.excisionMap (X := cylObj U) (cylLower U)ᶜ (cylCone U)

private lemma isIso_fromCylConePair_homology {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) {U : Set X} (hU : IsOpen U) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (fromCylConePair U) R n) := by
  let hMap {P Q : TopPair.{w}} (f : P ⟶ Q) := TopPair.singularHomologyMap f R n
  have _ := isIso_fromCylExcisionInter U
  have _ : IsIso (hMap (fromCylExcisionInter U)) :=
    ⟨⟨hMap (inv (fromCylExcisionInter U)), by simp [hMap, ← TopPair.singularHomologyMap_comp],
      by simp [hMap, ← TopPair.singularHomologyMap_comp]⟩⟩
  have _ := TopPair.isIso_singularHomologyMap_excisionMap_compl R (X := cylObj U) (cylCone U)
    (cylLower U) (closure_cylLower_subset_coneSubspace hU) n
  have _ := TopPair.isIso_singularHomologyMap_excisionMap_compl R (X := coneObj U) (coneSubspace U)
    (MappingCone.lowerClosedSet (subVal U)) (closure_lowerClosedSet_subset_coneSubspace hU) n
  have hsq : hMap (fromCylExcisionInter U) ≫ hMap (excCone U) =
      hMap (excCyl U) ≫ hMap (fromCylConePair U) := by
    rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
    exact congrArg hMap (TopPair.interPairMap_comp_excisionMap _ (fun _ h ↦ h) (fun _ h ↦ h))
  have _ : IsIso (hMap (excCyl U) ≫ hMap (fromCylConePair U)) := hsq ▸ inferInstance
  exact IsIso.of_isIso_comp_left (hMap (excCyl U)) _

private lemma isIso_fromCylConePair_cohomology {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) {U : Set X} (hU : IsOpen U)
    (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (fromCylConePair U) n) := by
  let cMap {P Q : TopPair.{w}} (f : P ⟶ Q) :=
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n
  have _ := isIso_fromCylExcisionInter U
  have _ : IsIso (cMap (fromCylExcisionInter U)) :=
    ⟨⟨cMap (inv (fromCylExcisionInter U)), by simp [cMap, ← TopPair.singularCohomologyMap_comp],
      by simp [cMap, ← TopPair.singularCohomologyMap_comp]⟩⟩
  have _ := TopPair.isIso_singularCohomologyMap_excisionMap_compl R k M (X := cylObj U) (cylCone U)
    (cylLower U) (closure_cylLower_subset_coneSubspace hU) n
  have _ := TopPair.isIso_singularCohomologyMap_excisionMap_compl R k M (X := coneObj U)
    (coneSubspace U) (MappingCone.lowerClosedSet (subVal U))
    (closure_lowerClosedSet_subset_coneSubspace hU) n
  have hsq : cMap (excCone U) ≫ cMap (fromCylExcisionInter U) =
      cMap (fromCylConePair U) ≫ cMap (excCyl U) := by
    rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
    exact congrArg cMap (TopPair.interPairMap_comp_excisionMap _ (fun _ h ↦ h) (fun _ h ↦ h))
  have _ : IsIso (cMap (fromCylConePair U) ≫ cMap (excCyl U)) := hsq ▸ inferInstance
  exact IsIso.of_isIso_comp_right (cMap (fromCylConePair U)) (cMap (excCyl U))

end PrivateHelpers2

/-- For open $U \subseteq X$, `MappingCone.mkBase` induces an isomorphism on relative singular
homology $H_n(X, U; R) \xrightarrow{\sim} H_n(\mathrm{C}_U, \mathrm{coneSubspace}\,U; R)$. -/
theorem isIso_singularHomologyMap_mkBase_coneSubspace
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    {X : Type w} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.mkBase
      (ContinuousMap.subtypeVal U))) (mapsTo_mkBase_coneSubspace U)) R n) := by
  have _ := TopPair.isIso_singularHomologyMap_of_homotopyEquiv (mkBaseCylPair U)
    (MappingCylinder.homotopyEquiv _).symm (cylSubspaceHomotopyEquiv U)
    (mkBaseCylPair_fst U) (mkBaseCylPair_snd U) R n
  have _ := isIso_fromCylConePair_homology R hU n
  rw [mkBase_coneSubspace_eq_comp U, TopPair.singularHomologyMap_comp]; exact inferInstance

/-- For open $U \subseteq X$, `MappingCone.mkBase` induces an isomorphism on relative singular
cohomology $H^n(\mathrm{C}_U, \mathrm{coneSubspace}\,U; M) \xrightarrow{\sim} H^n(X, U; M)$. -/
theorem isIso_singularCohomologyMap_mkBase_coneSubspace
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    {X : Type w} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (TopPair.ofSubsetMap
      (TopCat.ofHom (MappingCone.mkBase (ContinuousMap.subtypeVal U)))
      (mapsTo_mkBase_coneSubspace U)) n) := by
  have _ : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (mkBaseCylPair U) n) :=
    TopPair.isIso_singularCohomologyMap_of_forall_isIso (mkBaseCylPair U)
      (fun m ↦ mkBaseCylPair_fst U ▸
        (MappingCylinder.homotopyEquiv _).symm.isIso_singularCohomologyMap R k M m)
      (fun m ↦ mkBaseCylPair_snd U ▸
        (cylSubspaceHomotopyEquiv U).isIso_singularCohomologyMap R k M m) n
  have _ := isIso_fromCylConePair_cohomology R k M hU n
  rw [mkBase_coneSubspace_eq_comp U, TopPair.singularCohomologyMap_comp]; exact inferInstance

/-- Identity map carries the cone apex singleton `{v_U}` into `coneSubspace U`. -/
lemma mapsTo_id_apex_coneSubspace {X : Type w} [TopologicalSpace X] (U : Set X) :
    Set.MapsTo (𝟙 (TopCat.of (MappingCone (ContinuousMap.subtypeVal U))))
      {MappingCone.apex (ContinuousMap.subtypeVal U)} (coneSubspace U) :=
  fun _ hx ↦ Or.inl (Set.mem_singleton_iff.1 hx ▸ rfl)

/-- For open $U \subseteq X$, restricting from $(\mathrm{C}_U, \mathrm{coneSubspace}\,U)$ to
$(\mathrm{C}_U, \{v_U\})$ induces an isomorphism on relative singular cohomology in every degree. -/
theorem isIso_singularCohomologyMap_apex_coneSubspace
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    {X : Type w} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCone (ContinuousMap.subtypeVal U))))
        (mapsTo_id_apex_coneSubspace U)) n) := by
  let C_U := coneObj U; let vS : Set C_U := {MappingCone.apex (subVal U)}
  have _ : ContractibleSpace (coneSubspace U) := contractibleSpace_coneSubspace hU
  have _ := TauCeti.isIso_ofSubset_singularCohomologyπ_comp_reducedSingularCohomologyπ
    (R := R) (k := k) (M := M) vS n
  have _ := TauCeti.isIso_ofSubset_singularCohomologyπ_comp_reducedSingularCohomologyπ
    (R := R) (k := k) (M := M) (coneSubspace U : Set C_U) n
  let π_r := C_U.reducedSingularCohomologyπ R k M n
  have hcomm : TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (TopPair.ofSubsetMap
        (𝟙 C_U) (mapsTo_id_apex_coneSubspace U)) n ≫ ((TopPair.ofSubset
        (X := C_U) vS).singularCohomologyπ R k M n ≫ π_r) =
      (TopPair.ofSubset (X := C_U) (coneSubspace U)).singularCohomologyπ R k M n ≫ π_r :=
    (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ π_r)
      (TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ (R := R) (k := k)
        (M := M) (X := C_U) (S := coneSubspace U) (S' := vS) (mapsTo_id_apex_coneSubspace U) n)
  have _ : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (TopPair.ofSubsetMap
      (𝟙 C_U) (mapsTo_id_apex_coneSubspace U)) n ≫ ((TopPair.ofSubset
        (X := C_U) vS).singularCohomologyπ R k M n ≫ π_r)) := hcomm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ ((TopPair.ofSubset (X := C_U) vS).singularCohomologyπ R k M n
    ≫ π_r)

end OpenConeSubspace

/-! #### Open-Pair Cartan Formula and Top-Degree Square -/

section OpenCartanAndTopSquare

private abbrev cupPB {X Y₁ Y₂ : TopCat.{0}} (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁}
    {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂)
    (p q n : ℕ) (h : p + q = n) :=
  TopCat.singularRelativeCupPullback (ZMod 2) r2Inv r2Hom f₁ f₂ hA₁ hA₂ hZ p q n h
private abbrev coneSub {X : Type*} [TopologicalSpace X] (U : Set X) :=
  TopPair.ofSubset (X := coneObj U) (coneSubspace U)
private abbrev mkBaseHom {X : Type*} [TopologicalSpace X] (U : Set X) :=
  TopCat.ofHom (MappingCone.mkBase (subVal U))
private abbrev mkBasePair {X : Type*} [TopologicalSpace X] (U : Set X) :=
  TopPair.ofSubsetMap (mkBaseHom U) (mapsTo_mkBase_coneSubspace U)
private lemma singularRelativeCupPullback_r0_eq_r2 {X Y₁ Y₂ : TopCat.{0}} (f₁ : X ⟶ Y₁)
    (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n)
    (a : relModTwoCohomology (TopPair.ofSubset A₁) p)
    (b : relModTwoCohomology (TopPair.ofSubset A₂) q) :
    TopCat.singularRelativeCupPullback (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom f₁ f₂ hA₁ hA₂ hZ p q n h
      a b = cupPB f₁ f₂ hA₁ hA₂ hZ p q n h a b := rfl
private lemma singularRelativeCup_r0_eq_r2 {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (p q n : ℕ) (h : p + q = n) (a : relModTwoCohomology (TopPair.ofSubset U) p)
    (b : relModTwoCohomology (TopPair.ofSubset V) q) :
    TopCat.singularRelativeCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom U V hU hV p q n h a b =
      TopCat.singularRelativeCup (ZMod 2) r2Inv r2Hom U V hU hV p q n h a b := rfl
private lemma homotopic_id_const_of_contractible {Y : Type} [TopologicalSpace Y]
    [ContractibleSpace Y] (y₀ : Y) :
    Nonempty (TopCat.Homotopy (𝟙 (TopCat.of Y)) (TopCat.const y₀)) := by
  obtain ⟨y₁, ⟨H₁⟩⟩ := (contractible_iff_id_nullhomotopic Y).1 inferInstance
  let γ := PathConnectedSpace.somePath y₁ y₀
  exact ⟨H₁.trans ⟨⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩, fun _ ↦ γ.source,
    fun _ ↦ γ.target⟩⟩
private lemma mono_of_contractible_subspace {X : TopCat.{0}} (S : Set X) [ContractibleSpace S]
    (n : ℕ) : Mono (pairπ₂ (TopPair.ofSubset (X := X) S) n) := by
  let P := TopPair.ofSubset (X := X) S; cases n with | zero => exact inferInstance | succ m =>
    obtain ⟨y₀⟩ := (inferInstance : Nonempty S)
    obtain ⟨hht⟩ := homotopic_id_const_of_contractible y₀
    have hht' : TopCat.Homotopy (𝟙 P.snd) (P.map ≫ TopCat.const y₀) := hht
    have : Epi (TopCat.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂) P.map m) :=
      epi_of_epi_fac <| by rw [← TopCat.singularCohomologyMap_comp,
        ← hht'.congr_singularCohomologyMap R₂ (ZMod 2) R₂ m, TopCat.singularCohomologyMap_id]
    exact mono_pi_of_epi_map P m
private lemma contractibleSpace_prod_subtype {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace A] [ContractibleSpace B] : ContractibleSpace (A × B) := by
  obtain ⟨a₀, ⟨Ha⟩⟩ := (contractible_iff_id_nullhomotopic A).1 inferInstance
  obtain ⟨b₀, ⟨Hb⟩⟩ := (contractible_iff_id_nullhomotopic B).1 inferInstance
  exact (contractible_iff_id_nullhomotopic _).2 ⟨(a₀, b₀), ⟨{
    toFun := fun p ↦ (Ha (p.1, p.2.1), Hb (p.1, p.2.2))
    continuous_toFun := (Ha.continuous.comp (continuous_fst.prodMk (continuous_fst.comp
      continuous_snd))).prodMk (Hb.continuous.comp (continuous_fst.prodMk (continuous_snd.comp
        continuous_snd)))
    map_zero_left := fun ⟨a, b⟩ ↦ Prod.ext (Ha.map_zero_left a) (Hb.map_zero_left b)
    map_one_left := fun ⟨a, b⟩ ↦ Prod.ext (Ha.map_one_left a) (Hb.map_one_left b) }⟩⟩
private lemma cohomology_alt_cancel {A B C : TopCat.{0}} (i : A ⟶ B) (p : B ⟶ C)
    (s₁ s₂ c₀ : C ⟶ B) (m : ℕ) (y : B.singularCohomology R₀ (ZMod 2) R₀ m)
    (h1 : TopCat.Homotopy i (i ≫ p ≫ s₁)) (h2 : TopCat.Homotopy (i ≫ p ≫ s₂) (i ≫ p ≫ c₀)) :
    cohMap₀ i m (y - cohMap₀ p m (cohMap₀ s₁ m y + cohMap₀ s₂ m y - cohMap₀ c₀ m y)) = 0 := by
  have hcp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (w) :
      cohMap₀ f m (cohMap₀ g m w) = cohMap₀ (f ≫ g) m w := by
    dsimp only [cohMap₀]; rw [TopCat.singularCohomologyMap_comp]; rfl
  simp only [map_sub, map_add, hcp]; dsimp only [cohMap₀]
  rw [← h1.congr_singularCohomologyMap R₀ (ZMod 2) R₀ m,
    ← h2.congr_singularCohomologyMap R₀ (ZMod 2) R₀ m]; abel
private def coneProdHt {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {a₀ : A} (H : TopCat.Homotopy (𝟙 (TopCat.of A)) (TopCat.const a₀))
    {Q₀ : Set C} {S : Set ↥Q₀} (a : ↥S → A) (ha : Continuous a)
    (b : C(↥S, B)) (mk : A → B → C) (hmk : Continuous fun p : A × B ↦ mk p.1 p.2)
    (hmem : ∀ p : unitInterval × ↥S, mk (H (p.1, a p.2)) (b p.2) ∈ Q₀)
    {f₀ f₁ : TopCat.of ↥S ⟶ TopCat.of ↥Q₀}
    (h0 : ∀ q : ↥S, mk (a q) (b q) = (f₀ q).1)
    (h1 : ∀ q : ↥S, mk a₀ (b q) = (f₁ q).1) : TopCat.Homotopy f₀ f₁ where
  toFun p := ⟨mk (H (p.1, a p.2)) (b p.2), hmem p⟩
  continuous_toFun := (hmk.comp ((H.continuous.comp (continuous_fst.prodMk
    (ha.comp continuous_snd))).prodMk (b.continuous.comp continuous_snd))).subtype_mk _
  map_zero_left q := Subtype.ext <|
    (congrArg (mk · (b q)) (by rw [H.apply_zero, TopCat.hom_id]; rfl)).trans (h0 q)
  map_one_left q := Subtype.ext <|
    (congrArg (mk · (b q)) (by rw [H.apply_one]; rfl)).trans (h1 q)

private lemma mono_coneSubspace_union_pi {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {U : Set X₁} {V : Set X₂} (hU : IsOpen U) (hV : IsOpen V)
    (Q : Set (MappingCone (subVal U) × MappingCone (subVal V)))
    (hQ : Q = Prod.fst ⁻¹' coneSubspace U ∪ Prod.snd ⁻¹' coneSubspace V) (n : ℕ) :
    Mono (pairπ₂ (TopPair.ofSubset (X := TopCat.of (MappingCone (subVal U) ×
      MappingCone (subVal V))) Q) n) := by
  subst hQ; let C_U := MappingCone (subVal U); let C_V := MappingCone (subVal V)
  let v_U := MappingCone.apex (subVal U); let v_V := MappingCone.apex (subVal V)
  let hU₀ := apex_mem_coneSubspace U; let hV₀ := apex_mem_coneSubspace V
  let Q₀ : Set (C_U × C_V) := Prod.fst ⁻¹' coneSubspace U ∪ Prod.snd ⁻¹' coneSubspace V
  let P := TopPair.ofSubset (X := TopCat.of (C_U × C_V)) Q₀
  cases n with | zero => exact inferInstance | succ m =>
    have : ContractibleSpace (coneSubspace U) := contractibleSpace_coneSubspace hU
    have : ContractibleSpace (coneSubspace V) := contractibleSpace_coneSubspace hV
    obtain ⟨H_U⟩ := homotopic_id_const_of_contractible (⟨v_U, hU₀⟩ : coneSubspace U)
    obtain ⟨H_V⟩ := homotopic_id_const_of_contractible (⟨v_V, hV₀⟩ : coneSubspace V)
    let U_mv : Set ↥Q₀ := Subtype.val ⁻¹' (Prod.fst ⁻¹' coneSubspace U)
    let V_mv : Set ↥Q₀ := Subtype.val ⁻¹' (Prod.snd ⁻¹' coneSubspace V)
    have hUmv : IsOpen U_mv := (isOpen_coneSubspace hU).preimage
      (continuous_fst.comp continuous_subtype_val)
    have hVmv : IsOpen V_mv := (isOpen_coneSubspace hV).preimage
      (continuous_snd.comp continuous_subtype_val)
    have hcov : U_mv ∪ V_mv = Set.univ := Set.eq_univ_iff_forall.2 fun z ↦ z.2
    have hqval : Continuous (fun z : ↥(U_mv ∩ V_mv) ↦ z.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    let eUV : ↥(U_mv ∩ V_mv) ≃ₜ coneSubspace U × coneSubspace V :=
      { toFun := fun z ↦ (⟨z.1.1.1, z.2.1⟩, ⟨z.1.1.2, z.2.2⟩)
        invFun := fun w ↦ ⟨⟨(w.1.1, w.2.1), Or.inl w.1.2⟩, ⟨w.1.2, w.2.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := ((continuous_fst.comp hqval).subtype_mk _).prodMk
          ((continuous_snd.comp hqval).subtype_mk _)
        continuous_invFun := (((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _ }
    have := contractibleSpace_prod_subtype (A := coneSubspace U) (B := coneSubspace V)
    have : ContractibleSpace ↥(U_mv ∩ V_mv) := eUV.contractibleSpace
    let s₁ : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun p ↦ ⟨(v_U, p.2), Or.inl hU₀⟩,
      (continuous_const.prodMk continuous_snd).subtype_mk _⟩
    let s₂ : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun p ↦ ⟨(p.1, v_V), Or.inr hV₀⟩,
      (continuous_fst.prodMk continuous_const).subtype_mk _⟩
    let c₀ : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun _ ↦ ⟨(v_U, v_V), Or.inl hU₀⟩, continuous_const⟩
    let i₁ : TopCat.of ↥U_mv ⟶ P.snd := TopCat.ofHom (ContinuousMap.subtypeVal U_mv)
    let i₂ : TopCat.of ↥V_mv ⟶ P.snd := TopCat.ofHom (ContinuousMap.subtypeVal V_mv)
    have hval1 : Continuous fun q : ↥U_mv ↦ (⟨q.1.1.1, q.2⟩ : coneSubspace U) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hval2 : Continuous fun q : ↥V_mv ↦ (⟨q.1.1.2, q.2⟩ : coneSubspace V) :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hmk1 : Continuous fun p : coneSubspace U × C_V ↦ (p.1.1, p.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hmk2 : Continuous fun p : coneSubspace V × C_U ↦ (p.2, p.1.1) :=
      continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
    have hepi : Epi (cohMap₀ P.map m) := by
      refine (ModuleCat.epi_iff_surjective _).2 fun y ↦ ?_
      let z := y - cohMap₀ P.map m (cohMap₀ s₁ m y + cohMap₀ s₂ m y - cohMap₀ c₀ m y)
      have hz1 : cohMap₀ i₁ m z = 0 := cohomology_alt_cancel i₁ P.map s₁ s₂ c₀ m y
        (coneProdHt (f₀ := i₁) (f₁ := i₁ ≫ P.map ≫ s₁) H_U _ hval1 ⟨fun q ↦ q.1.1.2,
          continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
          (fun p b ↦ (p.1, b)) hmk1 (fun p ↦ Or.inl (H_U _).2) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (coneProdHt (f₀ := i₁ ≫ P.map ≫ s₂) (f₁ := i₁ ≫ P.map ≫ c₀) H_U _ hval1
          (ContinuousMap.const _ v_V) (fun p b ↦ (p.1, b)) hmk1 (fun _ ↦ Or.inr hV₀)
          (fun _ ↦ rfl) (fun _ ↦ rfl))
      have hz2 : cohMap₀ i₂ m z = 0 := by
        dsimp only [z]; rw [add_comm]
        exact cohomology_alt_cancel i₂ P.map s₂ s₁ c₀ m y
          (coneProdHt (f₀ := i₂) (f₁ := i₂ ≫ P.map ≫ s₂) H_V _ hval2 ⟨fun q ↦ q.1.1.1,
            continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
            (fun p b ↦ (b, p.1)) hmk2 (fun p ↦ Or.inr (H_V _).2) (fun _ ↦ rfl) (fun _ ↦ rfl))
          (coneProdHt (f₀ := i₂ ≫ P.map ≫ s₁) (f₁ := i₂ ≫ P.map ≫ c₀) H_V _ hval2
            (ContinuousMap.const _ v_U) (fun p b ↦ (b, p.1)) hmk2 (fun _ ↦ Or.inl hU₀)
            (fun _ ↦ rfl) (fun _ ↦ rfl))
      let qObj := TopCat.of ↥Q₀
      let toB := TopCat.singularCohomologyMayerVietorisToBiprod (X := qObj) R₀ (ZMod 2) R₀ U_mv V_mv
        m
      have hw : toB z = 0 := by
        have htot : toB = (toB ≫ biprod.fst) ≫ biprod.inl + (toB ≫ biprod.snd) ≫ biprod.inr :=
          (Category.comp_id _).symm.trans <| (congrArg (toB ≫ ·) biprod.total.symm).trans <| by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        rw [TopCat.singularCohomologyMayerVietorisToBiprod_fst,
          TopCat.singularCohomologyMayerVietorisToBiprod_snd] at htot
        have hz := ConcreteCategory.congr_hom htot z
        change toB z = (cohMap₀ i₁ m ≫ biprod.inl) z + (cohMap₀ i₂ m ≫ biprod.inr) z at hz
        simp only [ConcreteCategory.comp_apply, hz1, hz2, map_zero, add_zero] at hz; exact hz
      have hz0 : z = 0 := by
        cases m with
        | zero =>
          exact (ModuleCat.mono_iff_injective toB).1
            (TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero (X := qObj) R₀ (ZMod 2) R₀
              hUmv hVmv hcov) (hw.trans (map_zero _).symm)
        | succ k' =>
          obtain ⟨w, hwδ⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).1
            (TopCat.singularCohomologyMayerVietoris_exact₁ (X := qObj) R₀ (ZMod 2) R₀ hUmv hVmv
              hcov k' (k' + 1) rfl) z hw
          rw [← hwδ]; cases k' with
          | zero =>
            let w₀ : ↥(U_mv ∩ V_mv) := ⟨⟨(v_U, v_V), Or.inl hU₀⟩, ⟨hU₀, hV₀⟩⟩
            let cU := (TopCat.of ↥U_mv).singularCohomology R₀ (ZMod 2) R₀ 0
            let cV := (TopCat.of ↥V_mv).singularCohomology R₀ (ZMod 2) R₀ 0
            let elt : cU :=
              singularCohomologyZeroEval w₀ w • (TopCat.of ↥U_mv).singularCohomologyZeroOne
            have h1 := ConcreteCategory.congr_hom
              (TopCat.inl_singularCohomologyMayerVietorisFromBiprod (X := qObj) (R := R₀)
                (k := ZMod 2) (M := R₀) (U := U_mv) (V := V_mv) 0) elt
            have h2 := ConcreteCategory.congr_hom ((Category.assoc (biprod.inl (X := cU) (Y := cV))
              (TopCat.singularCohomologyMayerVietorisFromBiprod (X := qObj) R₀ (ZMod 2) R₀ U_mv
                V_mv 0) _).trans <| (congrArg (biprod.inl (X := cU) (Y := cV) ≫ ·)
                (TopCat.singularCohomologyMayerVietorisFromBiprod_δ (X := qObj) R₀ (ZMod 2) R₀
                  hUmv hVmv hcov 0 1 rfl)).trans comp_zero) elt
            rw [ConcreteCategory.comp_apply, h1, map_smul,
              TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ZMod 2),
              ← TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (k := ZMod 2)
                w₀ w] at h2
            exact h2
          | succ k'' =>
            have hiz := TauCeti.isZero_singularCohomology_of_contractibleSpace (R := R₀)
              (k := ZMod 2) (M := R₀) (TopCat.of ↥(U_mv ∩ V_mv)) (Nat.succ_ne_zero k'')
            have hw0 : w = 0 := by simpa using ConcreteCategory.congr_hom (hiz.eq_of_src (𝟙 _) 0) w
            rw [hw0, map_zero]; rfl
      exact ⟨_, (sub_eq_zero.1 hz0).symm⟩
    exact mono_pi_of_epi_map P m
private abbrev coneProd {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (U : Set X₁) (V : Set X₂) : TopCat.{0} :=
  TopCat.of (MappingCone (subVal U) × MappingCone (subVal V))
private abbrev coneFst {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (U : Set X₁) (V : Set X₂) : coneProd U V ⟶ coneObj U := TopCat.ofHom ContinuousMap.fst
private abbrev coneSnd {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (U : Set X₁) (V : Set X₂) : coneProd U V ⟶ coneObj V := TopCat.ofHom ContinuousMap.snd
private lemma eqRec_subset_eq_map_id {X : TopCat.{0}} {S T : Set X} (h : T = S)
    (hST : Set.MapsTo (𝟙 X) S T) (n : ℕ) (x : relModTwoCohomology (TopPair.ofSubset T) n) :
    h ▸ x = pairMap₂ (TopPair.ofSubsetMap (𝟙 X) hST) n x := by
  subst h; dsimp only [pairMap₂]; rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id]; rfl
private lemma singularRelativeCupPullback_id_id {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hZ : U ∪ V ⊆ (𝟙 X) ⁻¹' U ∪ (𝟙 X) ⁻¹' V)
    (d e : ℕ) (hde : d + e = d + e) (x : relModTwoCohomology (TopPair.ofSubset U) d)
    (y : relModTwoCohomology (TopPair.ofSubset V) e) :
    cupPB (𝟙 X) (𝟙 X) hU hV hZ d e (d + e) hde x y = TopCat.singularRelativeCup (ZMod 2) r2Inv
      r2Hom U V (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) d e _
      hde x y := by
  have hid : Continuous (ConcreteCategory.hom (𝟙 X)) := by
    change Continuous (TopCat.Hom.hom (𝟙 X)); rw [TopCat.hom_id]; exact continuous_id
  have hnat := TopCat.singularRelativeCup_naturality (ZMod 2) r2Inv r2Hom
    ((hU.preimage hid).preimage continuous_subtype_val)
    ((hV.preimage hid).preimage continuous_subtype_val) (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (𝟙 X) (fun _ h ↦ h) (fun _ h ↦ h) d e (d + e) hde x y
  rw [TopCat.singularRelativeCupPullback_apply, hnat, ← TopPair.singularCohomologyMap_comp_apply,
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (Set.mapsTo_id (U ∪ V))
      (Category.id_comp _)).trans (TopPair.ofSubsetMap_id _),
    TopPair.singularCohomologyMap_id, ModuleCat.id_apply]

private lemma relSq_coneSubspace_prod_cartan_step
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {Y₁ Y₂ : Type}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {A₁ : Set Y₁} {A₂ : Set Y₂}
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    (Q : Set (MappingCone (subVal A₁) × MappingCone (subVal A₂)))
    (hQsub : Q ⊆ coneFst A₁ A₂ ⁻¹' coneSubspace A₁ ∪ coneSnd A₁ A₂ ⁻¹' coneSubspace A₂)
    (p q k : ℕ) (a' : relModTwoCohomology (coneSub A₁) p)
    (b' : relModTwoCohomology (coneSub A₂) q) (i : Fin (k + 1)) :
    SteenrodSquares.cartanTermIdx (A := (coneProd A₁ A₂).modTwoCohomology) p q k
      (cohMap₂ (coneFst A₁ A₂) p (pairπ₂ (coneSub A₁) p a'))
      (cohMap₂ (coneSnd A₁ A₂) q (pairπ₂ (coneSub A₂) q b')) i =
      pairπ₂ (TopPair.ofSubset (X := coneProd A₁ A₂) Q) ((p + q) + k)
        ((by omega : (p + i.1) + (q + (k - i.1)) = (p + q) + k) ▸
          cupPB (coneFst A₁ A₂) (coneSnd A₁ A₂) (isOpen_coneSubspace hA₁) (isOpen_coneSubspace hA₂)
            hQsub (p + i.1) (q + (k - i.1)) ((p + i.1) + (q + (k - i.1))) rfl
            (relSq sqInst (coneSubspace A₁) i.1 p a')
            (relSq sqInst (coneSubspace A₂) (k - i.1) q b')) := by
  have hS₁ := isOpen_coneSubspace hA₁; have hS₂ := isOpen_coneSubspace hA₂
  let aπ := pairπ₂ (coneSub A₁) p a'; let bπ := pairπ₂ (coneSub A₂) q b'
  have h1 : (sqInst (coneProd A₁ A₂)).sq i.1 p (cohMap₂ (coneFst A₁ A₂) p aπ) =
      cohMap₂ (coneFst A₁ A₂) _ (pairπ₂ (coneSub A₁) _ (relSq sqInst _ i.1 p a')) :=
    (hSys.cohomology_naturality (coneFst A₁ A₂) i.1 p aπ).symm.trans
      (congrArg (cohMap₂ (coneFst A₁ A₂) _) (relSq_singularCohomologyπ hSys _ _ _ _).symm)
  have h2 : (sqInst (coneProd A₁ A₂)).sq (k - i.1) q (cohMap₂ (coneSnd A₁ A₂) q bπ) =
      cohMap₂ (coneSnd A₁ A₂) _ (pairπ₂ (coneSub A₂) _ (relSq sqInst _ (k - i.1) q b')) :=
    (hSys.cohomology_naturality (coneSnd A₁ A₂) (k - i.1) q bπ).symm.trans
      (congrArg (cohMap₂ (coneSnd A₁ A₂) _) (relSq_singularCohomologyπ hSys _ _ _ _).symm)
  change SteenrodSquares.cartanTermIdx (A := (coneProd A₁ A₂).modTwoCohomology) p q k
    (cohMap₂ (coneFst A₁ A₂) p aπ) (cohMap₂ (coneSnd A₁ A₂) q bπ) i = _
  rw [SteenrodSquares.cartanTermIdx_apply, h1, h2, eqRec_singularCohomologyπ (by omega),
    ← top_singularCup_eq_gmul]; congr 1
  exact (TopCat.singularCohomologyπ_singularRelativeCupPullback (ZMod 2) r2Inv r2Hom
    (coneFst A₁ A₂) (coneSnd A₁ A₂) hS₁ hS₂ hQsub (p + i.1) (q + (k - i.1)) _ rfl _ _).symm

private lemma relSq_coneSubspace_prod_cartan
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {Y₁ Y₂ : Type}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {A₁ : Set Y₁} {A₂ : Set Y₂}
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    (Q : Set (MappingCone (subVal A₁) × MappingCone (subVal A₂)))
    (hQ : Q = Prod.fst ⁻¹' coneSubspace A₁ ∪ Prod.snd ⁻¹' coneSubspace A₂)
    (hQsub : Q ⊆ coneFst A₁ A₂ ⁻¹' coneSubspace A₁ ∪ coneSnd A₁ A₂ ⁻¹' coneSubspace A₂)
    (p q k : ℕ) (a' : relModTwoCohomology (coneSub A₁) p)
    (b' : relModTwoCohomology (coneSub A₂) q) :
    relSq sqInst Q k (p + q) (cupPB (coneFst A₁ A₂) (coneSnd A₁ A₂) (isOpen_coneSubspace hA₁)
        (isOpen_coneSubspace hA₂) hQsub p q (p + q) rfl a' b') =
      ∑ i : Fin (k + 1), (by omega : (p + i.1) + (q + (k - i.1)) = (p + q) + k) ▸
        cupPB (coneFst A₁ A₂) (coneSnd A₁ A₂) (isOpen_coneSubspace hA₁) (isOpen_coneSubspace hA₂)
          hQsub (p + i.1) (q + (k - i.1)) ((p + i.1) + (q + (k - i.1))) rfl
          (relSq sqInst (coneSubspace A₁) i.1 p a')
          (relSq sqInst (coneSubspace A₂) (k - i.1) q b') := by
  have hS₁ := isOpen_coneSubspace hA₁; have hS₂ := isOpen_coneSubspace hA₂
  let PQ := TopPair.ofSubset (X := coneProd A₁ A₂) Q
  apply (ModuleCat.mono_iff_injective (pairπ₂ PQ ((p + q) + k))).1
    (mono_coneSubspace_union_pi hA₁ hA₂ Q hQ ((p + q) + k))
  have hπL : pairπ₂ PQ (p + q) (cupPB (coneFst A₁ A₂) (coneSnd A₁ A₂) hS₁ hS₂ hQsub p q (p + q)
      rfl a' b') = (coneProd A₁ A₂).singularCup (ZMod 2) r2Inv r2Hom p q (p + q) rfl
        (cohMap₂ (coneFst A₁ A₂) p (pairπ₂ (coneSub A₁) p a'))
        (cohMap₂ (coneSnd A₁ A₂) q (pairπ₂ (coneSub A₂) q b')) :=
    TopCat.singularCohomologyπ_singularRelativeCupPullback (ZMod 2) r2Inv r2Hom (coneFst A₁ A₂)
      (coneSnd A₁ A₂) hS₁ hS₂ hQsub p q (p + q) rfl a' b'
  rw [relSq_singularCohomologyπ hSys Q k (p + q), hπL, top_singularCup_eq_gmul,
    @IsSteenrodAlgebra.sq_mul_fin (coneProd A₁ A₂).modTwoCohomology _ _
      (sqInst _) (hSys.isSteenrodAlgebra _) p q k _ _, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ relSq_coneSubspace_prod_cartan_step hSys hA₁ hA₂ Q hQsub
    p q k a' b' i

private lemma relSq_open_cupPullback_pb {X Y₁ Y₂ : Type} [TopologicalSpace X] [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] (f₁ : TopCat.of X ⟶ TopCat.of Y₁) (f₂ : TopCat.of X ⟶ TopCat.of Y₂)
    {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (Q : Set (MappingCone (subVal A₁) × MappingCone (subVal A₂)))
    (hQsub : Q ⊆ coneFst A₁ A₂ ⁻¹' coneSubspace A₁ ∪ coneSnd A₁ A₂ ⁻¹' coneSubspace A₂)
    (δ : TopCat.of X ⟶ coneProd A₁ A₂) (hδ : Set.MapsTo δ Z Q)
    (hδ₁ : δ ≫ coneFst A₁ A₂ = f₁ ≫ mkBaseHom A₁) (hδ₂ : δ ≫ coneSnd A₁ A₂ = f₂ ≫ mkBaseHom A₂)
    {d e : ℕ} (hde : d + e = d + e) (u : relModTwoCohomology (coneSub A₁) d)
    (v : relModTwoCohomology (coneSub A₂) e) :
    pairMap₂ (TopPair.ofSubsetMap δ hδ) (d + e) (cupPB (coneFst A₁ A₂) (coneSnd A₁ A₂)
        (isOpen_coneSubspace hA₁) (isOpen_coneSubspace hA₂) hQsub d e (d + e) hde u v) =
      cupPB f₁ f₂ hA₁ hA₂ hZ d e (d + e) hde
        (pairMap₂ (mkBasePair A₁) d u) (pairMap₂ (mkBasePair A₂) e v) := by
  have hS₁ := isOpen_coneSubspace hA₁; have hS₂ := isOpen_coneSubspace hA₂
  have hZ₁ : Z ⊆ (δ ≫ coneFst A₁ A₂) ⁻¹' coneSubspace A₁ ∪
      (δ ≫ coneSnd A₁ A₂) ⁻¹' coneSubspace A₂ := fun _ hx ↦ by
    rw [hδ₁, hδ₂]; exact (hZ hx).elim (fun h ↦ Or.inl (mapsTo_mkBase_coneSubspace A₁ h))
      (fun h ↦ Or.inr (mapsTo_mkBase_coneSubspace A₂ h))
  have hZ₂ : Z ⊆ (f₁ ≫ mkBaseHom A₁) ⁻¹' coneSubspace A₁ ∪
      (f₂ ≫ mkBaseHom A₂) ⁻¹' coneSubspace A₂ := by rwa [← hδ₁, ← hδ₂]
  rw [TopCat.singularCohomologyMap_singularRelativeCupPullback (ZMod 2) r2Inv r2Hom _ _ hS₁ hS₂
    hQsub δ hδ hZ₁ d e (d + e) hde, TopCat.singularRelativeCupPullback_congr (ZMod 2) r2Inv r2Hom
    hδ₁ hδ₂ hS₁ hS₂ hZ₁ hZ₂ d e (d + e) hde,
    ← TopCat.singularRelativeCupPullback_singularCohomologyMap (ZMod 2) r2Inv r2Hom f₁ f₂
      (mkBaseHom A₁) (mkBaseHom A₂) hS₁ hS₂ hA₁ hA₂ (mapsTo_mkBase_coneSubspace A₁)
      (mapsTo_mkBase_coneSubspace A₂) hZ hZ₂ d e (d + e) hde]

/-- Open-pair pullback Cartan formula for `TopCat.singularRelativeCupPullback`:
for open $A_1 \subseteq Y_1$, $A_2 \subseteq Y_2$, maps $f_1 \colon X \to Y_1$,
$f_2 \colon X \to Y_2$, and $Z \subseteq f_1^{-1}(A_1) \cup f_2^{-1}(A_2)$,
$\mathrm{Sq}^k_{p+q}(a \smile_{\mathrm{pb}} b) =
\sum_{i=0}^k \mathrm{Sq}^i_p(a) \smile_{\mathrm{pb}} \mathrm{Sq}^{k-i}_q(b)$. -/
theorem relSq_open_cupPullback_cartan
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {X Y₁ Y₂ : Type}
    [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (f₁ : TopCat.of X ⟶ TopCat.of Y₁) (f₂ : TopCat.of X ⟶ TopCat.of Y₂)
    {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q k : ℕ)
    (a : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of Y₁) A₁) p)
    (b : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of Y₂) A₂) q) :
    relSq sqInst Z k (p + q) (TopCat.singularRelativeCupPullback (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
        f₁ f₂ hA₁ hA₂ hZ p q (p + q) rfl a b) =
      ∑ i : Fin (k + 1), (by omega : (p + i.1) + (q + (k - i.1)) = (p + q) + k) ▸
        TopCat.singularRelativeCupPullback (ZMod 2)
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
          f₁ f₂ hA₁ hA₂ hZ (p + i.1) (q + (k - i.1)) ((p + i.1) + (q + (k - i.1))) rfl
          (relSq sqInst A₁ i.1 p a) (relSq sqInst A₂ (k - i.1) q b) := by
  have _ := isIso_singularCohomologyMap_mkBase_coneSubspace R₂ (ZMod 2) R₂ hA₁ p
  have _ := isIso_singularCohomologyMap_mkBase_coneSubspace R₂ (ZMod 2) R₂ hA₂ q
  obtain ⟨a', ha'⟩ := (ModuleCat.epi_iff_surjective (pairMap₂ (mkBasePair A₁) p)).1 inferInstance a
  obtain ⟨b', hb'⟩ := (ModuleCat.epi_iff_surjective (pairMap₂ (mkBasePair A₂) q)).1 inferInstance b
  let Q : Set (MappingCone (subVal A₁) × MappingCone (subVal A₂)) :=
    Prod.fst ⁻¹' coneSubspace A₁ ∪ Prod.snd ⁻¹' coneSubspace A₂
  let δ : TopCat.of X ⟶ coneProd A₁ A₂ := TopCat.ofHom ⟨fun x ↦ (mkBaseHom A₁ (f₁ x),
    mkBaseHom A₂ (f₂ x)), ((mkBaseHom A₁).hom.continuous.comp f₁.hom.continuous).prodMk
      ((mkBaseHom A₂).hom.continuous.comp f₂.hom.continuous)⟩
  have hδ : Set.MapsTo δ Z Q := fun _ hx ↦ (hZ hx).elim
    (fun h ↦ Or.inl (mapsTo_mkBase_coneSubspace A₁ h))
    (fun h ↦ Or.inr (mapsTo_mkBase_coneSubspace A₂ h))
  have hL := congrArg (pairMap₂ (TopPair.ofSubsetMap δ hδ) ((p + q) + k))
    (relSq_coneSubspace_prod_cartan hSys hA₁ hA₂ Q rfl (fun _ h ↦ h) p q k a' b')
  rw [relSq_naturality hSys δ.hom hδ, relSq_open_cupPullback_pb f₁ f₂ hA₁ hA₂ hZ Q (fun _ h ↦ h)
    δ hδ (TopCat.ext fun _ ↦ rfl) (TopCat.ext fun _ ↦ rfl) rfl a' b', ha', hb', map_sum,
    ← singularRelativeCupPullback_r0_eq_r2] at hL
  refine hL.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [eqRec_singularCohomologyMap_pair, relSq_open_cupPullback_pb f₁ f₂ hA₁ hA₂ hZ Q (fun _ h ↦ h)
    δ hδ (TopCat.ext fun _ ↦ rfl) (TopCat.ext fun _ ↦ rfl) rfl,
    ← singularRelativeCupPullback_r0_eq_r2]; congr 1
  rw [(relSq_naturality hSys (mkBaseHom A₁).hom (mapsTo_mkBase_coneSubspace A₁) i.1 p a').trans
    (congrArg _ ha'), (relSq_naturality hSys (mkBaseHom A₂).hom (mapsTo_mkBase_coneSubspace A₂)
    (k - i.1) q b').trans (congrArg _ hb')]

/-- Open-pair relative cup Cartan formula: for open $U, V \subseteq X$,
$a \in H^p(X, U; \mathbb{Z}/2\mathbb{Z})$, and $b \in H^q(X, V; \mathbb{Z}/2\mathbb{Z})$,
$\mathrm{Sq}^k_{p+q}(a \smile_{\mathrm{rel}} b) =
\sum_{i=0}^k \mathrm{Sq}^i_p(a) \smile_{\mathrm{rel}} \mathrm{Sq}^{k-i}_q(b)$. -/
theorem relSq_open_cup_cartan {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (p q k : ℕ)
    (a : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) U) p)
    (b : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) V) q) :
    relSq sqInst (U ∪ V) k (p + q) (TopCat.singularRelativeCup (X := TopCat.of X) (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
        U V (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
        p q (p + q) rfl a b) =
      ∑ i : Fin (k + 1), (by omega : (p + i.1) + (q + (k - i.1)) = (p + q) + k) ▸
        TopCat.singularRelativeCup (X := TopCat.of X) (ZMod 2)
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
          U V (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
          (p + i.1) (q + (k - i.1)) ((p + i.1) + (q + (k - i.1))) rfl
          (relSq sqInst U i.1 p a) (relSq sqInst V (k - i.1) q b) := by
  have hZ : U ∪ V ⊆ (𝟙 (TopCat.of X)) ⁻¹' U ∪ (𝟙 (TopCat.of X)) ⁻¹' V := fun _ h ↦ h
  have hmain := relSq_open_cupPullback_cartan hSys (𝟙 (TopCat.of X)) (𝟙 (TopCat.of X)) hU hV hZ p
    q k a b
  rw [singularRelativeCupPullback_r0_eq_r2, singularRelativeCupPullback_id_id hU hV hZ,
    ← singularRelativeCup_r0_eq_r2] at hmain
  refine hmain.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [singularRelativeCupPullback_r0_eq_r2, singularRelativeCupPullback_id_id hU hV hZ,
    ← singularRelativeCup_r0_eq_r2]

/-- Top-degree relative Steenrod square on an open pair: for open $U \subseteq X$ and
$a \in H^p(X, U; \mathbb{Z}/2\mathbb{Z})$, $\mathrm{Sq}^p_p(a) = a \smile_{\mathrm{rel}} a$. -/
theorem relSq_open_self {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) (p : ℕ)
    (a : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) U) p) :
    relSq sqInst U p p a = (Set.union_self U) ▸ TopCat.singularRelativeCup (X := TopCat.of X)
      (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
      U U (hU.preimage continuous_subtype_val) (hU.preimage continuous_subtype_val)
      p p (p + p) rfl a a := by
  have _ := isIso_singularCohomologyMap_mkBase_coneSubspace R₂ (ZMod 2) R₂ hU p
  obtain ⟨a', ha'⟩ := (ModuleCat.epi_iff_surjective (pairMap₂ (mkBasePair U) p)).1 inferInstance a
  let C_U := coneObj U; let S : Set C_U := coneSubspace U; have hS := isOpen_coneSubspace hU
  have : ContractibleSpace S := contractibleSpace_coneSubspace hU
  have hSsub : S ⊆ (𝟙 C_U) ⁻¹' S ∪ (𝟙 C_U) ⁻¹' S := fun _ hx ↦ Or.inl hx
  have heq : relSq sqInst S p p a' = cupPB (𝟙 C_U) (𝟙 C_U) hS hS hSsub p p (p + p) rfl a' a' := by
    apply (ModuleCat.mono_iff_injective (pairπ₂ (TopPair.ofSubset S) (p + p))).1
      (mono_of_contractible_subspace (X := C_U) S (p + p))
    let aπ : C_U.modTwoCohomology p := pairπ₂ (TopPair.ofSubset (X := C_U) S) p a'
    have hR : pairπ₂ (TopPair.ofSubset S) (p + p) (cupPB (𝟙 C_U) (𝟙 C_U) hS hS hSsub p p _ rfl a'
        a') = C_U.singularCup (ZMod 2) r2Inv r2Hom p p (p + p) rfl aπ aπ := by
      rw [TopCat.singularCohomologyπ_singularRelativeCupPullback, ConcreteCategory.congr_hom
        (TopCat.singularCohomologyMap_id (R := R₂) (k := ZMod 2) (M := R₂) C_U p) aπ]; rfl
    rw [relSq_singularCohomologyπ hSys S p p a', hR, top_singularCup_eq_gmul]
    exact (hSys.isSteenrodAlgebra C_U).sq_self p aπ
  have hUself : U ⊆ (𝟙 (TopCat.of X)) ⁻¹' U ∪ (𝟙 (TopCat.of X)) ⁻¹' U := fun _ hx ↦ Or.inl hx
  have hUU : U ∪ U ⊆ (𝟙 (TopCat.of X)) ⁻¹' U ∪ (𝟙 (TopCat.of X)) ⁻¹' U := fun _ h ↦ h
  have hUin : Set.MapsTo (𝟙 (TopCat.of X)) U (U ∪ U) := fun _ h ↦ Or.inl h
  have hrec : (Set.union_self U) ▸ TopCat.singularRelativeCup (X := TopCat.of X) (ZMod 2)
      r2Inv r2Hom U U (hU.preimage continuous_subtype_val) (hU.preimage continuous_subtype_val)
      p p (p + p) rfl a a =
      cupPB (𝟙 (TopCat.of X)) (𝟙 (TopCat.of X)) hU hU hUself p p (p + p) rfl a a := by
    rw [← singularRelativeCupPullback_id_id hU hU hUU p p rfl a a,
      eqRec_subset_eq_map_id (Set.union_self U) hUin (p + p),
      TopCat.singularRelativeCupPullback_apply, TopCat.singularRelativeCupPullback_apply,
      ← TopPair.singularCohomologyMap_comp_apply]
    exact congrArg (fun φ ↦ (TopPair.singularCohomologyMap φ (p + p)) _)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _))
  have hnat := congrArg (pairMap₂ (mkBasePair U) (p + p)) heq
  rw [relSq_naturality hSys (mkBaseHom U).hom (mapsTo_mkBase_coneSubspace U) p p a', ha'] at hnat
  have hmkZ : U ⊆ (mkBaseHom U ≫ 𝟙 C_U) ⁻¹' S ∪ (mkBaseHom U ≫ 𝟙 C_U) ⁻¹' S :=
    fun _ hx ↦ Or.inl (mapsTo_mkBase_coneSubspace U hx)
  have hmkZ' : U ⊆ (𝟙 (TopCat.of X) ≫ mkBaseHom U) ⁻¹' S ∪
      (𝟙 (TopCat.of X) ≫ mkBaseHom U) ⁻¹' S := fun _ hx ↦ Or.inl (mapsTo_mkBase_coneSubspace U hx)
  have hmkEq : mkBaseHom U ≫ 𝟙 C_U = 𝟙 (TopCat.of X) ≫ mkBaseHom U :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  rw [singularRelativeCup_r0_eq_r2]; refine hnat.trans (hrec ▸ ?_)
  rw [TopCat.singularCohomologyMap_singularRelativeCupPullback (ZMod 2) r2Inv r2Hom (𝟙 C_U) (𝟙 C_U)
      hS hS hSsub (mkBaseHom U) (mapsTo_mkBase_coneSubspace U) hmkZ p p _ rfl a' a',
    TopCat.singularRelativeCupPullback_congr (ZMod 2) r2Inv r2Hom hmkEq hmkEq hS hS hmkZ hmkZ' p p _
      rfl, ← TopCat.singularRelativeCupPullback_singularCohomologyMap (ZMod 2) r2Inv r2Hom
      (𝟙 (TopCat.of X)) (𝟙 (TopCat.of X)) (mkBaseHom U) (mkBaseHom U) hS hS hU hU
      (mapsTo_mkBase_coneSubspace U) (mapsTo_mkBase_coneSubspace U) hUself hmkZ' p p _ rfl a' a',
    ha']

end OpenCartanAndTopSquare

end PaperLib.AlgebraicTopology
