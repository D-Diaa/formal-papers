module

public import PaperLib.Condensed.CondensedAb.Exactness.GeneratorsInternalHom
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Basic.UnivLE
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.ConcreteCategory.Elementwise
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveColimits
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Condensed.AB
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Epi
import Mathlib.Condensed.Functors
import Mathlib.Data.DFinsupp.Small
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Small.Basic
import Mathlib.Tactic.FinCases

/-!
# Condensed Abelian Groups: Compact Projective Generators, AB3–AB6, and Discrete Homs

This module establishes the foundational categorical and exactness properties of condensed
`R`-modules `CondensedMod.{u} R` and condensed abelian groups `CondensedAb.{u}` under standard
Lean axioms:

1. **Compact projective generators `R[S]` on `Stonean` spaces**:
   For every extremally disconnected compact Hausdorff space `S : Stonean.{u}`, the free
   condensed `R`-module `(Condensed.free R).obj S.toCondensed` is projective
   (`freeStonean_projective`), finitely presentable (`IsFinitelyPresentable.{u}` and
   `IsFinitelyPresentable.{u + 1}`), and preserves arbitrary coproducts via `preadditiveCoyoneda`
   (yielding `Hom(R[S], ∐ M_i) ≃+ ⨁_i Hom(R[S], M_i)` and finite-sum factorizations). The family
   `stoneanFreeObjProp R` is separating and detecting, yields explicit epimorphic presentations
   from coproducts of `R[S_i]`, and implies `EnoughProjectives (CondensedMod.{u} R)` (in
   particular `EnoughProjectives CondensedAb.{u}`).
2. **Simultaneous Grothendieck axioms `AB3`, `AB3*`, `AB4`, `AB4*`, `AB5`, and `AB6`**:
   We establish `IsIPC` (`AB6`, products commute with filtered colimits) in `Type v` (for small
   shapes), `ModuleCat.{u + 1} R`, extensive sheaves on `Stonean.{u}`, and `CondensedMod.{u} R`,
   packaging `AB3`, `AB3*`, `AB4`, `AB4*`, `AB5`, `AB6`, and exactness of products, coproducts,
   and filtered colimits on short exact sequences in `condensedAb_arbitraryProduct_colimit_exact`.
3. **Locally constant functions from discrete homs**:
   For `S : CompHaus.{u}` and `M : ModuleCat.{u + 1} R`, we construct canonical additive (and
   `ℤ`-linear) equivalences identifying `Hom(R[S], M_disc)` with `LocallyConstant S M`, together
   with `@[simp]` naturality and roundtrip rules (`condensedAb_discreteHom_localConstant_simp`).
4. **Non-vacuity witnesses**:
   We provide concrete non-zero compact projective generators `ℤ[Fin 2]` and `ℤ[*]`, an explicit
   rank-2 computation of `Hom(ℤ[Fin 2], ℤ_disc)`, and a non-trivial infinite-product filtered
   colimit witness for `AB6` in `CondensedAb.{u}`.
-/

public section

universe w' w v u u₁ v₁

open CategoryTheory Limits Opposite
open scoped ZeroObject DirectSum

namespace PaperLib.Condensed.SixFuncSolidMeasures

noncomputable section

/-! ### Part 1: Compact Projective Generators `R[S]` on `Stonean` Spaces -/

section StoneanFreeHom

variable {R : Type (u + 1)} [Ring R]

/-- Canonical additive equivalence `Hom(R[S], M) ≃+ M(S)` for a `Stonean` test space `S`. -/
def freeStoneanHomEquiv (S : Stonean.{u}) (M : CondensedMod.{u} R) :
    ((Condensed.free R).obj S.toCondensed ⟶ M) ≃+ M.obj.obj ⟨S.compHaus⟩ :=
  AbExactness.freeCondensedModAdjunctionAddEquiv R S.compHaus M

@[simp]
theorem freeStoneanHomEquiv_comp_right (S : Stonean.{u}) {M N : CondensedMod.{u} R}
    (f : (Condensed.free R).obj S.toCondensed ⟶ M) (g : M ⟶ N) :
    freeStoneanHomEquiv S N (f ≫ g) = g.hom.app ⟨S.compHaus⟩ (freeStoneanHomEquiv S M f) := by
  let f' : (Condensed.free R).obj S.compHaus.toCondensed ⟶ M := f
  change AbExactness.freeCondensedModAdjunctionAddEquiv R S.compHaus N (f' ≫ g) =
    g.hom.app ⟨S.compHaus⟩
      (AbExactness.freeCondensedModAdjunctionAddEquiv R S.compHaus M f')
  rw [AbExactness.freeCondensedModAdjunctionAddEquiv_apply,
    AbExactness.freeCondensedModAdjunctionAddEquiv_apply]
  exact AbExactness.freeCondensedModAdjunctionHomEquiv_comp_right R S.compHaus f' g

theorem freeStoneanHomEquiv_comp_left {S T : Stonean.{u}} (φ : S ⟶ T)
    (M : CondensedMod.{u} R) (f : (Condensed.free R).obj T.toCondensed ⟶ M) :
    freeStoneanHomEquiv S M ((Condensed.free R).map (stoneanToCondensed.map φ) ≫ f) =
      M.obj.map (Stonean.toCompHaus.map φ).op (freeStoneanHomEquiv T M f) := by
  let f' : (Condensed.free R).obj T.compHaus.toCondensed ⟶ M := f
  change AbExactness.freeCondensedModAdjunctionAddEquiv R S.compHaus M
      ((Condensed.free R).map (compHausToCondensed.map (Stonean.toCompHaus.map φ)) ≫ f') =
    M.obj.map (Stonean.toCompHaus.map φ).op
      (AbExactness.freeCondensedModAdjunctionAddEquiv R T.compHaus M f')
  rw [AbExactness.freeCondensedModAdjunctionAddEquiv_apply,
    AbExactness.freeCondensedModAdjunctionAddEquiv_apply]
  exact AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R
    (Stonean.toCompHaus.map φ) M f'

@[simp]
theorem freeStoneanHomEquiv_symm_comp_right (S : Stonean.{u}) {M N : CondensedMod.{u} R}
    (x : M.obj.obj ⟨S.compHaus⟩) (g : M ⟶ N) :
    (freeStoneanHomEquiv S M).symm x ≫ g =
      (freeStoneanHomEquiv S N).symm (g.hom.app ⟨S.compHaus⟩ x) := by
  apply (freeStoneanHomEquiv S N).injective
  rw [freeStoneanHomEquiv_comp_right, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

@[simp]
theorem freeStoneanHomEquiv_symm_comp_left {S T : Stonean.{u}} (φ : S ⟶ T)
    (M : CondensedMod.{u} R) (x : M.obj.obj ⟨T.compHaus⟩) :
    (Condensed.free R).map (stoneanToCondensed.map φ) ≫ (freeStoneanHomEquiv T M).symm x =
      (freeStoneanHomEquiv S M).symm (M.obj.map (Stonean.toCompHaus.map φ).op x) := by
  apply (freeStoneanHomEquiv S M).injective
  rw [freeStoneanHomEquiv_comp_left, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

private def coyonedaFreeStoneanIso (S : Stonean.{u}) :
    coyoneda.obj (op ((Condensed.free R).obj S.toCondensed)) ≅
      AbExactness.evalStonean R S ⋙ CategoryTheory.forget (ModuleCat.{u + 1} R) :=
  NatIso.ofComponents (fun M ↦ (freeStoneanHomEquiv (R := R) S M).toEquiv.toIso) fun g ↦ by
    ext f; exact freeStoneanHomEquiv_comp_right S f g

private def preadditiveCoyonedaFreeStoneanIso (S : Stonean.{u}) :
    preadditiveCoyoneda.obj (op ((Condensed.free R).obj S.toCondensed)) ≅
      AbExactness.evalStonean R S ⋙
        forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1} :=
  NatIso.ofComponents (fun M ↦ AddEquiv.toAddCommGrpIso (freeStoneanHomEquiv (R := R) S M))
    fun g ↦ by ext f; exact freeStoneanHomEquiv_comp_right S f g

end StoneanFreeHom

section ProjectiveAndCompact

private lemma small_discrete_of_univLE (I : Type w) [UnivLE.{w, u + 1}] :
    Small.{u + 1} (Discrete I) :=
  ⟨⟨Shrink.{u + 1} I, ⟨⟨fun x ↦ equivShrink I x.as, fun y ↦ ⟨(equivShrink I).symm y⟩,
    fun ⟨_⟩ ↦ by simp, fun _ ↦ by simp⟩⟩⟩⟩

private lemma addCommGrp_hasColimitsOfShape (J : Type w) [Category.{v} J] [UnivLE.{w, u + 1}] :
    HasColimitsOfShape J AddCommGrpCat.{u + 1} :=
  have : Small.{u + 1} J := UnivLE.small J; inferInstance

/-- Existence of arbitrary `(u + 1)`-small coproducts in `CondensedMod.{u} R`. -/
lemma condensedMod_hasCoproduct (R : Type (u + 1)) [Ring R]
    {I : Type w} [UnivLE.{w, u + 1}] (M : I → CondensedMod.{u} R) :
    HasCoproduct M := by
  have : Small.{u + 1} (Discrete I) := small_discrete_of_univLE I
  have : HasColimitsOfShape (Discrete I) AddCommGrpCat.{u + 1} := inferInstance
  have : HasColimitsOfShape (Discrete I) (ModuleCat.{u + 1} R) := inferInstance
  have : HasColimitsOfShape (Discrete I) (CondensedMod.{u} R) := inferInstance
  exact inferInstance

/-- Every free condensed `R`-module `R[S]` on a `Stonean` space `S` is projective. -/
theorem freeStonean_projective (R : Type (u + 1)) [Ring R] (S : Stonean.{u}) :
    Projective ((Condensed.free R).obj S.toCondensed) :=
  AbExactness.projective_free_stonean R S

/-- Every free condensed abelian group `ℤ[S]` on a `Stonean` space `S` is projective. -/
theorem freeAbStonean_projective (S : Stonean.{u}) :
    Projective ((Condensed.freeAb.{u}).obj S.toCondensed) :=
  freeStonean_projective (ULift.{u + 1} ℤ) S

/-- `Hom(R[S], -)` preserves colimits of any `(u + 1)`-small filtered diagram. -/
theorem freeStonean_preservesColimitsOfShape_filtered (R : Type (u + 1)) [Ring R]
    (S : Stonean.{u}) (J : Type w) [Category.{v} J]
    [UnivLE.{w, u + 1}] [UnivLE.{v, u + 1}] [IsFiltered J] :
    PreservesColimitsOfShape J (coyoneda.obj (op ((Condensed.free R).obj S.toCondensed))) := by
  have : HasColimitsOfShape J (AddCommGrpCat.{u + 1}) := addCommGrp_hasColimitsOfShape J
  have : HasColimitsOfShape J (ModuleCat.{u + 1} R) := inferInstance
  have : PreservesColimitsOfShape J (AbExactness.evalStonean R S) := inferInstance
  have hf : PreservesFilteredColimitsOfSize.{v, w}
      (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, v, w}
      (CategoryTheory.forget (ModuleCat.{u + 1} R))
  have : PreservesColimitsOfShape J (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    hf.preserves_filtered_colimits J
  have : PreservesColimitsOfShape J
      (AbExactness.evalStonean R S ⋙ CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    Limits.comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso (coyonedaFreeStoneanIso (R := R) S).symm

/-- `Hom(R[S], -)` preserves filtered colimits of size `{v, w}` whenever `v, w ≤ u + 1`. -/
theorem freeStonean_preservesFilteredColimitsOfSize (R : Type (u + 1)) [Ring R]
    (S : Stonean.{u}) [UnivLE.{w, u + 1}] [UnivLE.{v, u + 1}] :
    PreservesFilteredColimitsOfSize.{v, w}
      (coyoneda.obj (op ((Condensed.free R).obj S.toCondensed))) where
  preserves_filtered_colimits J _ _ := freeStonean_preservesColimitsOfShape_filtered R S J

/-- `Hom(R[S], -)` preserves filtered colimits in the native morphism universe `u + 1`. -/
theorem freeStonean_preservesFilteredColimits (R : Type (u + 1)) [Ring R] (S : Stonean.{u}) :
    PreservesFilteredColimits (coyoneda.obj (op ((Condensed.free R).obj S.toCondensed))) :=
  freeStonean_preservesFilteredColimitsOfSize R S

/-- `Hom(R[S], -)` preserves `u`-small filtered colimits. -/
theorem freeStonean_preservesFilteredColimits_small (R : Type (u + 1)) [Ring R]
    (S : Stonean.{u}) :
    PreservesFilteredColimitsOfSize.{u, u}
      (coyoneda.obj (op ((Condensed.free R).obj S.toCondensed))) :=
  freeStonean_preservesFilteredColimitsOfSize R S

/-- Every `R[S]` on a `Stonean` space is finitely presentable (`IsFinitelyPresentable.{u + 1}`). -/
theorem freeStonean_isFinitelyPresentable (R : Type (u + 1)) [Ring R] (S : Stonean.{u}) :
    IsFinitelyPresentable.{u + 1} ((Condensed.free R).obj S.toCondensed) :=
  (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.{u + 1}).mpr
    (freeStonean_preservesFilteredColimitsOfSize R S)

/-- Every `R[S]` on a `Stonean` space is `u`-finitely presentable (`IsFinitelyPresentable.{u}`). -/
theorem freeStonean_isFinitelyPresentable_small (R : Type (u + 1)) [Ring R] (S : Stonean.{u}) :
    IsFinitelyPresentable.{u} ((Condensed.free R).obj S.toCondensed) :=
  (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.{u}).mpr
    (freeStonean_preservesFilteredColimitsOfSize R S)

/-- Every free condensed abelian group `ℤ[S]` on a `Stonean` space is finitely presentable. -/
theorem freeAbStonean_isFinitelyPresentable (S : Stonean.{u}) :
    IsFinitelyPresentable.{u + 1} ((Condensed.freeAb.{u}).obj S.toCondensed) :=
  freeStonean_isFinitelyPresentable (ULift.{u + 1} ℤ) S

/-- Every free condensed abelian group `ℤ[S]` on a `Stonean` space is `u`-finitely presentable. -/
theorem freeAbStonean_isFinitelyPresentable_small (S : Stonean.{u}) :
    IsFinitelyPresentable.{u} ((Condensed.freeAb.{u}).obj S.toCondensed) :=
  freeStonean_isFinitelyPresentable_small (ULift.{u + 1} ℤ) S

/-- `Hom(R[S], -)` valued in `AddCommGrpCat.{u + 1}` preserves all `(u + 1)`-small colimits. -/
theorem freeStonean_preadditiveCoyoneda_preservesColimitsOfShape (R : Type (u + 1)) [Ring R]
    (S : Stonean.{u}) (J : Type w) [Category.{v} J] [UnivLE.{w, u + 1}] :
    PreservesColimitsOfShape J
      (preadditiveCoyoneda.obj (op ((Condensed.free R).obj S.toCondensed))) := by
  have : HasColimitsOfShape J (AddCommGrpCat.{u + 1}) := addCommGrp_hasColimitsOfShape J
  have : HasColimitsOfShape J (ModuleCat.{u + 1} R) := inferInstance
  have : PreservesColimitsOfShape J (AbExactness.evalStonean R S) := inferInstance
  have : PreservesColimitsOfShape J (forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}) :=
    inferInstance
  have : PreservesColimitsOfShape J
      (AbExactness.evalStonean R S ⋙
        forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}) :=
    Limits.comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso (preadditiveCoyonedaFreeStoneanIso (R := R) S).symm

/-- For every `Stonean` space `S`, `Hom(R[S], -)` preserves `I`-indexed coproducts. -/
theorem freeStonean_preadditiveCoyoneda_preservesCoproducts (R : Type (u + 1)) [Ring R]
    (S : Stonean.{u}) (I : Type w) [UnivLE.{w, u + 1}] :
    PreservesColimitsOfShape (Discrete I)
      (preadditiveCoyoneda.obj (op ((Condensed.free R).obj S.toCondensed))) :=
  freeStonean_preadditiveCoyoneda_preservesColimitsOfShape R S (Discrete I)

private abbrev directSumCofan (I : Type w) [UnivLE.{w, u + 1}]
    (G : I → AddCommGrpCat.{u + 1}) : Cofan G := by
  classical
  have : Small.{u + 1} (⨁ i, G i) := inferInstanceAs (Small.{u + 1} (Π₀ i, G i))
  exact Cofan.mk (AddCommGrpCat.of (Shrink.{u + 1} (⨁ i, G i)))
    fun i ↦ AddCommGrpCat.ofHom
      (Shrink.addEquiv.symm.toAddMonoidHom.comp (DirectSum.of (fun j ↦ (G j : Type (u + 1))) i))

private lemma directSumCofan_ι_apply (I : Type w) [UnivLE.{w, u + 1}]
    (G : I → AddCommGrpCat.{u + 1}) (i : I) (g : G i) :
    have : Small.{u + 1} (⨁ j, G j) := inferInstanceAs (Small.{u + 1} (Π₀ j, G j))
    (directSumCofan I G).ι.app ⟨i⟩ g =
      (Shrink.addEquiv (α := ⨁ j, G j)).symm
        (@DirectSum.of I (fun j ↦ (G j : Type (u + 1))) _
          (fun a b ↦ Classical.propDecidable (a = b)) i g) := by
  classical
  rfl

private def isColimitDirectSumCofan (I : Type w) [UnivLE.{w, u + 1}]
    (G : I → AddCommGrpCat.{u + 1}) : IsColimit (directSumCofan I G) where
  desc s := by
    classical
    have : Small.{u + 1} (⨁ i, G i) := inferInstanceAs (Small.{u + 1} (Π₀ i, G i))
    exact AddCommGrpCat.ofHom
      ((DirectSum.toAddMonoid fun i ↦ (s.ι.app ⟨i⟩).hom).comp Shrink.addEquiv.toAddMonoidHom)
  fac s j := by
    classical
    have : Small.{u + 1} (⨁ i, G i) := inferInstanceAs (Small.{u + 1} (Π₀ i, G i))
    rcases j with ⟨i⟩; ext x; simp [directSumCofan]
  uniq s m hm := by
    classical
    have : Small.{u + 1} (⨁ i, G i) := inferInstanceAs (Small.{u + 1} (Π₀ i, G i))
    ext x
    obtain ⟨y, rfl⟩ := (Shrink.addEquiv (α := ⨁ i, G i)).symm.surjective x
    have hcomp : m.hom.comp (Shrink.addEquiv (α := ⨁ i, G i)).symm.toAddMonoidHom =
        DirectSum.toAddMonoid (fun i ↦ (s.ι.app ⟨i⟩).hom) := by
      apply DirectSum.addHom_ext
      intro i g
      have hmi := ConcreteCategory.congr_hom (hm ⟨i⟩) g
      rw [ConcreteCategory.comp_apply, directSumCofan_ι_apply] at hmi
      rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
      exact hmi
    have h1 := congr_arg (fun k : (⨁ i, G i) →+ s.pt ↦ k y) hcomp
    change m ((Shrink.addEquiv (α := ⨁ i, G i)).symm y) =
      (DirectSum.toAddMonoid fun i ↦ (s.ι.app ⟨i⟩).hom)
        ((Shrink.addEquiv (α := ⨁ i, G i)) ((Shrink.addEquiv (α := ⨁ i, G i)).symm y))
    rw [AddEquiv.apply_symm_apply]; exact h1

private def coproductAddCommGrpIsoDirectSum {I : Type w} [UnivLE.{w, u + 1}]
    (G : I → AddCommGrpCat.{u + 1}) [HasCoproduct G] :
    (∐ G : AddCommGrpCat.{u + 1}) ≃+ ⨁ i, G i := by
  have : Small.{u + 1} (⨁ i, G i) := inferInstanceAs (Small.{u + 1} (Π₀ i, G i))
  let iso : (∐ G : AddCommGrpCat.{u + 1}) ≅ (directSumCofan I G).pt :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (isColimitDirectSumCofan I G)
  exact iso.addCommGroupIsoToAddEquiv.trans Shrink.addEquiv

private lemma coproductAddCommGrpIsoDirectSum_symm_of {I : Type w} [DecidableEq I]
    [UnivLE.{w, u + 1}] (G : I → AddCommGrpCat.{u + 1}) [HasCoproduct G]
    (i : I) (g : G i) :
    (coproductAddCommGrpIsoDirectSum G).symm (DirectSum.of (fun j ↦ (G j : Type (u + 1))) i g) =
      Sigma.ι G i g := by
  have : Small.{u + 1} (⨁ j, G j) := inferInstanceAs (Small.{u + 1} (Π₀ j, G j))
  dsimp [coproductAddCommGrpIsoDirectSum]
  let cIso : (∐ G : AddCommGrpCat.{u + 1}) ≅ (directSumCofan I G).pt :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor G))
      (isColimitDirectSumCofan I G)
  have hc := IsColimit.comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit (Discrete.functor G)) (isColimitDirectSumCofan I G) ⟨i⟩
  have hcg := ConcreteCategory.congr_hom hc g
  rw [ConcreteCategory.comp_apply, directSumCofan_ι_apply] at hcg
  change cIso.inv ((Shrink.addEquiv (α := ⨁ j, G j)).symm
      (DirectSum.of (fun j ↦ (G j : Type (u + 1))) i g)) = Sigma.ι G i g
  have hdeq : ‹DecidableEq I› = (fun a b ↦ Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have h : cIso.inv ((Shrink.addEquiv (α := ⨁ j, G j)).symm
      (@DirectSum.of I (fun j ↦ (G j : Type (u + 1))) _ ‹DecidableEq I› i g)) =
    cIso.inv ((Shrink.addEquiv (α := ⨁ j, G j)).symm
      (@DirectSum.of I (fun j ↦ (G j : Type (u + 1))) _
        (fun a b ↦ Classical.propDecidable (a = b)) i g)) :=
    congr_arg (fun d : DecidableEq I ↦ cIso.inv ((Shrink.addEquiv (α := ⨁ j, G j)).symm
      (@DirectSum.of I (fun j ↦ (G j : Type (u + 1))) _ d i g))) hdeq
  exact h.trans hcg

/-- Canonical additive isomorphism `Hom(R[S], ∐ M_i) ≃+ ⨁_i Hom(R[S], M_i)` witnessing
compactness of `R[S]` with respect to arbitrary coproducts. -/
def freeStoneanCoproductHomEquiv (R : Type (u + 1)) [Ring R] (S : Stonean.{u})
    {I : Type w} [UnivLE.{w, u + 1}] (M : I → CondensedMod.{u} R) :
    have := condensedMod_hasCoproduct R M
    ((Condensed.free R).obj S.toCondensed ⟶ ∐ M) ≃+
      ⨁ i : I, ((Condensed.free R).obj S.toCondensed ⟶ M i) := by
  let F := preadditiveCoyoneda.obj (op ((Condensed.free R).obj S.toCondensed))
  have : PreservesColimitsOfShape (Discrete I) F :=
    freeStonean_preadditiveCoyoneda_preservesCoproducts R S I
  have : HasCoproduct M := condensedMod_hasCoproduct R M
  have : Small.{u + 1} (Discrete I) := small_discrete_of_univLE I
  have : HasCoproduct (fun i ↦ F.obj (M i)) := inferInstance
  let iso1 : F.obj (∐ M) ≅ ∐ (fun i ↦ F.obj (M i)) := PreservesCoproduct.iso F M
  exact iso1.addCommGroupIsoToAddEquiv.trans
    (coproductAddCommGrpIsoDirectSum (fun i ↦ F.obj (M i)))

@[simp]
theorem freeStoneanCoproductHomEquiv_symm_of (R : Type (u + 1)) [Ring R] (S : Stonean.{u})
    {I : Type w} [DecidableEq I] [UnivLE.{w, u + 1}] (M : I → CondensedMod.{u} R)
    (i : I) (g : (Condensed.free R).obj S.toCondensed ⟶ M i) :
    have := condensedMod_hasCoproduct R M
    (freeStoneanCoproductHomEquiv R S M).symm
        (DirectSum.of (fun j ↦ (Condensed.free R).obj S.toCondensed ⟶ M j) i g) =
      g ≫ Sigma.ι M i := by
  classical
  let F := preadditiveCoyoneda.obj (op ((Condensed.free R).obj S.toCondensed))
  have : PreservesColimitsOfShape (Discrete I) F :=
    freeStonean_preadditiveCoyoneda_preservesCoproducts R S I
  have : HasCoproduct M := condensedMod_hasCoproduct R M
  have : Small.{u + 1} (Discrete I) := small_discrete_of_univLE I
  have : HasCoproduct (fun i ↦ F.obj (M i)) := inferInstance
  let e₁ := (PreservesCoproduct.iso F M).addCommGroupIsoToAddEquiv
  let e₂ := coproductAddCommGrpIsoDirectSum (fun j ↦ F.obj (M j))
  let g' : F.obj (M i) := g
  have htrans : (e₁.trans e₂).symm
      (DirectSum.of (fun j ↦ (F.obj (M j) : Type (u + 1))) i g') =
      e₁.symm (e₂.symm (DirectSum.of (fun j ↦ (F.obj (M j) : Type (u + 1))) i g')) :=
    AddEquiv.symm_trans_apply e₁ e₂
      (DirectSum.of (fun j ↦ (F.obj (M j) : Type (u + 1))) i g')
  have hsymm := coproductAddCommGrpIsoDirectSum_symm_of (fun j ↦ F.obj (M j)) i g'
  have hcomp : Sigma.ι (fun j ↦ F.obj (M j)) i ≫ sigmaComparison F M = F.map (Sigma.ι M i) := by
    rw [← Limits.map_ι_comp_inv_sigmaComparison F M i, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have h2 := ConcreteCategory.congr_hom hcomp g'
  change (e₁.trans e₂).symm
      (DirectSum.of (fun j ↦ (F.obj (M j) : Type (u + 1))) i g') = g ≫ Sigma.ι M i
  rw [htrans, hsymm]; exact h2

@[simp]
theorem freeStoneanCoproductHomEquiv_comp_iota (R : Type (u + 1)) [Ring R] (S : Stonean.{u})
    {I : Type w} [DecidableEq I] [UnivLE.{w, u + 1}] (M : I → CondensedMod.{u} R)
    (i : I) (g : (Condensed.free R).obj S.toCondensed ⟶ M i) :
    have := condensedMod_hasCoproduct R M
    freeStoneanCoproductHomEquiv R S M (g ≫ Sigma.ι M i) =
      DirectSum.of (fun j ↦ (Condensed.free R).obj S.toCondensed ⟶ M j) i g := by
  have := condensedMod_hasCoproduct R M
  apply (freeStoneanCoproductHomEquiv R S M).symm.injective
  rw [AddEquiv.symm_apply_apply, freeStoneanCoproductHomEquiv_symm_of]

/-- Every morphism `R[S] ⟶ ∐ M_i` factors as a finite sum into individual summands `M_i`. -/
theorem freeStonean_hom_coproduct_factorization (R : Type (u + 1)) [Ring R] (S : Stonean.{u})
    {I : Type w} [UnivLE.{w, u + 1}] (M : I → CondensedMod.{u} R)
    (f : have := condensedMod_hasCoproduct R M; (Condensed.free R).obj S.toCondensed ⟶ ∐ M) :
    have := condensedMod_hasCoproduct R M
    ∃ (F : Finset I) (g : ∀ i, (Condensed.free R).obj S.toCondensed ⟶ M i),
      f = ∑ i ∈ F, g i ≫ Sigma.ι M i := by
  classical
  have := condensedMod_hasCoproduct R M
  let e := freeStoneanCoproductHomEquiv R S M; let x := e f
  refine ⟨x.support, fun i ↦ x i, ?_⟩
  have hx : (∑ i ∈ x.support, DirectSum.of (fun j ↦ (Condensed.free R).obj S.toCondensed ⟶ M j)
      i (x i)) = x := DirectSum.sum_support_of x
  have hsymm := congr_arg e.symm hx.symm
  rw [AddEquiv.symm_apply_apply, map_sum] at hsymm
  exact hsymm.trans
    (Finset.sum_congr rfl fun i _ ↦ freeStoneanCoproductHomEquiv_symm_of R S M i (x i))

end ProjectiveAndCompact

section GenerationAndEnoughProjectives

/-- The `ObjectProperty` of `CondensedMod.{u} R` spanned by `R[S]` for `S : Stonean.{u}`. -/
def stoneanFreeObjProp (R : Type (u + 1)) [Ring R] : ObjectProperty (CondensedMod.{u} R) :=
  ObjectProperty.ofObj (fun S : Stonean.{u} ↦ (Condensed.free R).obj S.toCondensed)

@[simp]
theorem stoneanFreeObjProp_mem_of_stonean (R : Type (u + 1)) [Ring R] (S : Stonean.{u}) :
    stoneanFreeObjProp R ((Condensed.free R).obj S.toCondensed) := ⟨S⟩

/-- The family `{R[S] | S : Stonean.{u}}` is separating in `CondensedMod.{u} R`. -/
theorem stoneanFreeObjProp_isSeparating (R : Type (u + 1)) [Ring R] :
    (stoneanFreeObjProp R).IsSeparating := by
  intro M N f g hfg
  rw [AbExactness.hom_ext_iff_stonean]; intro S; ext x
  simpa using congr_arg (freeStoneanHomEquiv S N) (hfg _ ⟨S⟩ ((freeStoneanHomEquiv S M).symm x))

/-- The family `{R[S] | S : Stonean.{u}}` is detecting in `CondensedMod.{u} R`. -/
theorem stoneanFreeObjProp_isDetecting (R : Type (u + 1)) [Ring R] :
    (stoneanFreeObjProp R).IsDetecting :=
  (stoneanFreeObjProp_isSeparating R).isDetecting

/-- Every condensed `R`-module admits an epimorphism from a coproduct of free condensed modules
`R[S_i]` on `Stonean` spaces `S_i`. -/
theorem condensedMod_exists_epi_coproduct_freeStonean (R : Type (u + 1)) [Ring R]
    (M : CondensedMod.{u} R) :
    ∃ (ι : Type (u + 1)) (S : ι → Stonean.{u})
      (p : ∐ (fun i ↦ (Condensed.free R).obj (S i).toCondensed) ⟶ M), Epi p := by
  let ι : Type (u + 1) := (S : Stonean.{u}) × (M.obj.obj ⟨S.compHaus⟩)
  let Sfn : ι → Stonean.{u} := fun i ↦ i.1
  let p : ∐ (fun i ↦ (Condensed.free R).obj (Sfn i).toCondensed) ⟶ M :=
    Sigma.desc fun i ↦ (freeStoneanHomEquiv i.1 M).symm i.2
  refine ⟨ι, Sfn, p, ?_⟩
  rw [CondensedMod.epi_iff_surjective_on_stonean]
  intro S x
  let i : ι := ⟨S, x⟩
  let u := Sigma.ι (fun j ↦ (Condensed.free R).obj (Sfn j).toCondensed) i
  refine ⟨u.hom.app ⟨S.compHaus⟩ (freeStoneanHomEquiv S _ (𝟙 _)), ?_⟩
  have hp : (u ≫ p) = (freeStoneanHomEquiv S M).symm x := Sigma.ι_comp_desc _ i
  have h1 : p.hom.app ⟨S.compHaus⟩ (u.hom.app ⟨S.compHaus⟩
      (freeStoneanHomEquiv S _ (𝟙 _))) = freeStoneanHomEquiv S M (u ≫ p) := by
    rw [← freeStoneanHomEquiv_comp_right, ← freeStoneanHomEquiv_comp_right, Category.id_comp]
  rw [h1, hp, AddEquiv.apply_symm_apply]

/-- `CondensedMod.{u} R` has enough projectives, built from coproducts of `R[S]`. -/
theorem condensedMod_enoughProjectives (R : Type (u + 1)) [Ring R] :
    EnoughProjectives (CondensedMod.{u} R) where
  presentation M := by
    obtain ⟨ι, S, p, hp⟩ := condensedMod_exists_epi_coproduct_freeStonean R M
    have : ∀ i : ι, Projective ((Condensed.free R).obj (S i).toCondensed) :=
      fun i ↦ freeStonean_projective R (S i)
    exact ⟨⟨∐ (fun i ↦ (Condensed.free R).obj (S i).toCondensed), p⟩⟩

/-- `CondensedAb.{u}` has enough projectives. -/
theorem condensedAb_enoughProjectives : EnoughProjectives CondensedAb.{u} :=
  condensedMod_enoughProjectives (ULift.{u + 1} ℤ)

/-- Combined characterization of free condensed `R`-modules on `Stonean` spaces as compact
projective generators of `CondensedMod.{u} R`. -/
theorem condensedMod_freeExtrDisc_compactProjectiveGen (R : Type (u + 1)) [Ring R] :
    (∀ S : Stonean.{u}, Projective ((Condensed.free R).obj S.toCondensed)) ∧
    (∀ S : Stonean.{u},
      IsFinitelyPresentable.{u + 1} ((Condensed.free R).obj S.toCondensed) ∧
      IsFinitelyPresentable.{u} ((Condensed.free R).obj S.toCondensed)) ∧
    (∀ (S : Stonean.{u}) (I : Type (u + 1)),
      PreservesColimitsOfShape (Discrete I)
        (preadditiveCoyoneda.obj (op ((Condensed.free R).obj S.toCondensed)))) ∧
    (stoneanFreeObjProp R).IsSeparating ∧
    (stoneanFreeObjProp R).IsDetecting ∧
    (∀ M : CondensedMod.{u} R, ∃ (ι : Type (u + 1)) (S : ι → Stonean.{u})
      (p : ∐ (fun i ↦ (Condensed.free R).obj (S i).toCondensed) ⟶ M), Epi p) ∧
    EnoughProjectives (CondensedMod.{u} R) :=
  ⟨freeStonean_projective R,
   fun S ↦ ⟨freeStonean_isFinitelyPresentable R S, freeStonean_isFinitelyPresentable_small R S⟩,
   fun S I ↦ freeStonean_preadditiveCoyoneda_preservesCoproducts R S I,
   stoneanFreeObjProp_isSeparating R, stoneanFreeObjProp_isDetecting R,
   condensedMod_exists_epi_coproduct_freeStonean R, condensedMod_enoughProjectives R⟩

/-- Free condensed abelian groups `ℤ[S]` on `Stonean` spaces form compact projective generators
for `CondensedAb.{u}`, yielding explicit epimorphic presentations and `EnoughProjectives`. -/
theorem condensedAb_freeExtrDisc_compactProjectiveGen :
    (∀ S : Stonean.{u}, Projective ((Condensed.freeAb.{u}).obj S.toCondensed)) ∧
    (∀ S : Stonean.{u},
      IsFinitelyPresentable.{u + 1} ((Condensed.freeAb.{u}).obj S.toCondensed) ∧
      IsFinitelyPresentable.{u} ((Condensed.freeAb.{u}).obj S.toCondensed)) ∧
    (∀ (S : Stonean.{u}) (I : Type (u + 1)),
      PreservesColimitsOfShape (Discrete I)
        (preadditiveCoyoneda.obj (op ((Condensed.freeAb.{u}).obj S.toCondensed)))) ∧
    (stoneanFreeObjProp (ULift.{u + 1} ℤ)).IsSeparating ∧
    (stoneanFreeObjProp (ULift.{u + 1} ℤ)).IsDetecting ∧
    (∀ M : CondensedAb.{u}, ∃ (ι : Type (u + 1)) (S : ι → Stonean.{u})
      (p : ∐ (fun i ↦ (Condensed.freeAb.{u}).obj (S i).toCondensed) ⟶ M), Epi p) ∧
    EnoughProjectives CondensedAb.{u} :=
  condensedMod_freeExtrDisc_compactProjectiveGen (ULift.{u + 1} ℤ)

end GenerationAndEnoughProjectives

/-! ### Part 2: Simultaneous Grothendieck Axioms AB3, AB3*, AB4, AB4*, AB5, and AB6 -/

section GrothendieckPredicates

/-- Product of a family of filtered categories is filtered. -/
theorem isFiltered_pi {ι : Type w} (J : ι → Type w') [∀ i, Category.{v₁} (J i)]
    [∀ i, IsFiltered (J i)] : IsFiltered (∀ i, J i) where
  nonempty := ⟨fun i ↦ (IsFiltered.nonempty (C := J i)).some⟩
  cocone_objs x y := ⟨fun i ↦ IsFiltered.max (x i) (y i),
    fun i ↦ IsFiltered.leftToMax (x i) (y i), fun i ↦ IsFiltered.rightToMax (x i) (y i), trivial⟩
  cocone_maps x y f g := ⟨fun i ↦ IsFiltered.coeq (f i) (g i),
    fun i ↦ IsFiltered.coeqHom (f i) (g i), by ext i; exact IsFiltered.coeq_condition (f i) (g i)⟩

/-- Grothendieck's axiom `AB3`: `C` is abelian and admits all small colimits. -/
def IsAB3 (C : Type u₁) [Category.{v₁} C] : Prop := Nonempty (Abelian C) ∧ HasColimits C

/-- Grothendieck's axiom `AB3*`: `C` is abelian and admits all small limits. -/
def IsAB3Star (C : Type u₁) [Category.{v₁} C] : Prop := Nonempty (Abelian C) ∧ HasLimits C

/-- Grothendieck's axiom `AB6` (at universe size `w`): for `w`-small `ι` and `J_i` filtered,
`colim_{(j_i)} ∏_i F_i(j_i) ⟶ ∏_i colim_{j_i} F_i(j_i)` is an isomorphism. -/
def IsAB6 (C : Type u₁) [Category.{v₁} C] [HasProducts.{w} C]
    [HasFilteredColimitsOfSize.{w, w} C] : Prop :=
  ∀ (ι : Type w) (J : ι → Type w) [∀ i, SmallCategory (J i)] [∀ i, IsFiltered (J i)]
    (F : ∀ i, J i ⥤ C), let _ := isFiltered_pi J; IsIso (colimitPointwiseProductToProductColimit F)

theorem isAB3_iff (C : Type u₁) [Category.{v₁} C] [Abelian C] : IsAB3 C ↔ HasColimits C :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨⟨inferInstance⟩, h⟩⟩

theorem isAB3Star_iff (C : Type u₁) [Category.{v₁} C] [Abelian C] : IsAB3Star C ↔ HasLimits C :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨⟨inferInstance⟩, h⟩⟩

theorem isAB6_iff_isIPC (C : Type u₁) [Category.{v₁} C] [HasProducts.{w} C]
    [HasFilteredColimitsOfSize.{w, w} C] : IsAB6.{w} C ↔ IsIPC.{w} C := by
  constructor
  · intro h
    refine ⟨fun ι ↦ IsIPCOfShape.of_isIso fun J _ _ F _ ↦ ?_⟩
    let _ := isFiltered_pi J; exact ⟨inferInstance, h ι J F⟩
  · intro h ι J _ _ F
    let _ := isFiltered_pi J; have := h.isIPCOfShape ι; infer_instance

/-- Canonical isomorphism `colim_{(j_i)} ∏_i F_i(j_i) ≅ ∏_i colim_{j_i} F_i(j_i)` under `AB6`. -/
def ab6ProductColimitIso {C : Type u₁} [Category.{v₁} C] [HasProducts.{w} C]
    [HasFilteredColimitsOfSize.{w, w} C] (hAB6 : IsAB6.{w} C)
    {ι : Type w} (J : ι → Type w) [∀ i, SmallCategory (J i)] [∀ i, IsFiltered (J i)]
    (F : ∀ i, J i ⥤ C) :
    let _ := isFiltered_pi J; colimit (pointwiseProduct F) ≅ ∏ᶜ fun i ↦ colimit (F i) :=
  let _ := isFiltered_pi J
  have : IsIso (colimitPointwiseProductToProductColimit F) := hAB6 ι J F
  asIso (colimitPointwiseProductToProductColimit F)

theorem isAB6_nonempty_iso {C : Type u₁} [Category.{v₁} C] [HasProducts.{w} C]
    [HasFilteredColimitsOfSize.{w, w} C] (hAB6 : IsAB6.{w} C)
    {ι : Type w} (J : ι → Type w) [∀ i, SmallCategory (J i)] [∀ i, IsFiltered (J i)]
    (F : ∀ i, J i ⥤ C) :
    let _ := isFiltered_pi J
    Nonempty (colimit (pointwiseProduct F) ≅ ∏ᶜ fun i ↦ colimit (F i)) :=
  ⟨ab6ProductColimitIso hAB6 J F⟩

end GrothendieckPredicates

section IPCTypeAndTransfer

private lemma types_hasProducts [UnivLE.{w, v}] : HasProducts.{w} (Type v) :=
  fun _ ↦ inferInstance

private lemma types_pi_ext {ι : Type w} {G : ι → Type v} [HasProduct G] {x y : ∏ᶜ G}
    (h : ∀ s : ι, Limits.Pi.π G s x = Limits.Pi.π G s y) : x = y := by
  have hhom : (TypeCat.ofHom (fun _ : PUnit.{v + 1} ↦ x) : PUnit.{v + 1} ⟶ ∏ᶜ G) =
      TypeCat.ofHom (fun _ ↦ y) := by
    apply Limits.Pi.hom_ext; intro s; ext; exact h s
  exact ConcreteCategory.congr_hom hhom PUnit.unit

private lemma types_isIso_colimitPointwiseProductToProductColimit_of_univLE
    {ι : Type w} {J : ι → Type w} [∀ i, SmallCategory (J i)] [∀ i, IsFiltered (J i)]
    [UnivLE.{w, v}] [HasProductsOfShape ι (Type v)] (F : ∀ i, J i ⥤ Type v) :
    let _ := isFiltered_pi J
    IsIso (colimitPointwiseProductToProductColimit F) := by
  let _ := isFiltered_pi J
  have : Small.{v} ι := UnivLE.small ι
  refine (isIso_iff_bijective _).2 ⟨fun y y' hy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨ky, yk₀, hyk₀⟩ := Types.jointly_surjective' y
    obtain ⟨ky', yk₀', hyk₀'⟩ := Types.jointly_surjective' y'
    let k := IsFiltered.max ky ky'
    let yk : (pointwiseProduct F).obj k :=
      (pointwiseProduct F).map (IsFiltered.leftToMax ky ky') yk₀
    let yk' : (pointwiseProduct F).obj k :=
      (pointwiseProduct F).map (IsFiltered.rightToMax ky ky') yk₀'
    obtain rfl : y = colimit.ι (pointwiseProduct F) k yk := by
      simp only [k, yk, colimit.w_apply, hyk₀]
    obtain rfl : y' = colimit.ι (pointwiseProduct F) k yk' := by
      simp only [k, yk', colimit.w_apply, hyk₀']
    dsimp at yk yk'
    have hch : ∀ s : ι, ∃ (i' : J s) (hi' : k s ⟶ i'),
        (F s).map hi' (Limits.Pi.π (fun s ↦ (F s).obj (k s)) s yk) =
          (F s).map hi' (Limits.Pi.π (fun s ↦ (F s).obj (k s)) s yk') := by
      intro s
      have hy₁ := ConcreteCategory.congr_hom
        (ι_colimitPointwiseProductToProductColimit_π F k s) yk
      have hy₂ := ConcreteCategory.congr_hom
        (ι_colimitPointwiseProductToProductColimit_π F k s) yk'
      change (Limits.Pi.π (fun s ↦ colimit (F s)) s)
          (colimitPointwiseProductToProductColimit F (colimit.ι (pointwiseProduct F) k yk)) =
        colimit.ι (F s) (k s) (Limits.Pi.π (fun s ↦ (F s).obj (k s)) s yk) at hy₁
      change (Limits.Pi.π (fun s ↦ colimit (F s)) s)
          (colimitPointwiseProductToProductColimit F (colimit.ι (pointwiseProduct F) k yk')) =
        colimit.ι (F s) (k s) (Limits.Pi.π (fun s ↦ (F s).obj (k s)) s yk') at hy₂
      rw [← hy, hy₁, Types.FilteredColimit.colimit_eq_iff] at hy₂
      obtain ⟨i₀, f₀, g₀, h₀⟩ := hy₂
      refine ⟨IsFiltered.coeq f₀ g₀, f₀ ≫ IsFiltered.coeqHom f₀ g₀, ?_⟩
      conv_rhs => rw [IsFiltered.coeq_condition]
      simp only [Functor.map_comp, ConcreteCategory.comp_apply, h₀]
    choose k' f hk' using hch
    apply Types.colimit_sound' f f
    refine types_pi_ext fun s ↦ ?_
    have h1 := ConcreteCategory.congr_hom (Limits.Pi.map_π (fun i ↦ (F i).map (f i)) s) yk
    have h2 := ConcreteCategory.congr_hom (Limits.Pi.map_π (fun i ↦ (F i).map (f i)) s) yk'
    change Limits.Pi.π (fun i ↦ (F i).obj (k' i)) s ((pointwiseProduct F).map f yk) =
      (F s).map (f s) (Limits.Pi.π (fun i ↦ (F i).obj (k i)) s yk) at h1
    change Limits.Pi.π (fun i ↦ (F i).obj (k' i)) s ((pointwiseProduct F).map f yk') =
      (F s).map (f s) (Limits.Pi.π (fun i ↦ (F i).obj (k i)) s yk') at h2
    exact h1.trans ((hk' s).trans h2.symm)
  · have hch : ∀ s : ι, ∃ (i : J s) (xi : (F s).obj i),
        colimit.ι (F s) i xi = Limits.Pi.π (fun s ↦ colimit (F s)) s x :=
      fun s ↦ Types.jointly_surjective' _
    choose k p hk using hch
    let q : (pointwiseProduct F).obj k :=
      (Types.Small.productIso (fun s ↦ (F s).obj (k s))).inv (equivShrink _ p)
    refine ⟨colimit.ι (pointwiseProduct F) k q, ?_⟩
    refine types_pi_ext fun s ↦ ?_
    have h1 := ConcreteCategory.congr_hom (ι_colimitPointwiseProductToProductColimit_π F k s) q
    change (Limits.Pi.π (fun s ↦ colimit (F s)) s)
        (colimitPointwiseProductToProductColimit F (colimit.ι (pointwiseProduct F) k q)) =
      colimit.ι (F s) (k s) (Limits.Pi.π (fun s ↦ (F s).obj (k s)) s q) at h1
    have h2 : Limits.Pi.π (fun s ↦ (F s).obj (k s)) s q = p s := by simp [q]
    rw [h1, h2, hk s]

private lemma types_isIPC_of_univLE [UnivLE.{w, v}] :
    have : HasProducts.{w} (Type v) := types_hasProducts
    IsIPC.{w} (Type v) :=
  have : HasProducts.{w} (Type v) := types_hasProducts
  { isIPCOfShape := fun ι ↦
      ⟨fun J _ _ F c hc ↦ by
        have : ∀ i, HasColimit (F i) := fun i ↦ ⟨_, hc i⟩
        let _ := isFiltered_pi J
        have : HasColimit (pointwiseProduct F) := inferInstance
        have hiso : IsIso (colimitPointwiseProductToProductColimit F) :=
          types_isIso_colimitPointwiseProductToProductColimit_of_univLE F
        have hcol : Nonempty (IsColimit (coconePointwiseProduct fun i ↦ colimit.cocone (F i))) :=
          ((colimit.isColimit (pointwiseProduct F)).nonempty_isColimit_iff_isIso_desc).2 hiso
        let e : coconePointwiseProduct c ≅
            coconePointwiseProduct (fun i ↦ colimit.cocone (F i)) :=
          coconePointwiseProductIso _ fun i ↦ (hc i).uniqueUpToIso (colimit.isColimit (F i))
        rwa [(IsColimit.equivIsoColimit e).nonempty_congr]⟩ }

private def reflectsPointwiseProductIso
    {C : Type u₁} [Category.{v₁} C] {D : Type u} [Category.{v} D]
    (G : C ⥤ D) {ι : Type w} {J : ι → Type w} [∀ i, Category.{w} (J i)]
    [HasProductsOfShape ι C] [HasProductsOfShape ι D]
    [PreservesLimitsOfShape (Discrete ι) G] (F : ∀ i, J i ⥤ C) :
    pointwiseProduct F ⋙ G ≅ pointwiseProduct (fun i ↦ F i ⋙ G) :=
  NatIso.ofComponents (fun k ↦ PreservesProduct.iso G (fun i ↦ (F i).obj (k i)))
    fun {k k'} f ↦ by
      refine Limits.Pi.hom_ext _ _ fun s ↦ ?_
      dsimp [Functor.pi, pointwiseProduct]
      change (G.map (Limits.Pi.map fun i ↦ (F i).map (f i)) ≫
        (PreservesProduct.iso G fun i ↦ (F i).obj (k' i)).hom) ≫
          Limits.Pi.π (fun i ↦ G.obj ((F i).obj (k' i))) s =
        ((PreservesProduct.iso G fun i ↦ (F i).obj (k i)).hom ≫
          Limits.Pi.map fun i ↦ G.map ((F i).map (f i))) ≫
          Limits.Pi.π (fun i ↦ G.obj ((F i).obj (k' i))) s
      rw [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π, Category.assoc]
      have h1 : Limits.Pi.map (fun i ↦ G.map ((F i).map (f i))) ≫
          Limits.Pi.π (fun i ↦ G.obj ((F i).obj (k' i))) s =
          Limits.Pi.π (fun i ↦ G.obj ((F i).obj (k i))) s ≫ G.map ((F s).map (f s)) :=
        Limits.Pi.map_π _ s
      have h2 : Limits.Pi.map (fun i ↦ (F i).map (f i)) ≫
          Limits.Pi.π (fun i ↦ (F i).obj (k' i)) s =
          Limits.Pi.π (fun i ↦ (F i).obj (k i)) s ≫ (F s).map (f s) := Limits.Pi.map_π _ s
      rw [h1, ← G.map_comp, h2, G.map_comp, PreservesProduct.iso_hom, piComparison_comp_π_assoc]

private lemma coconePointwiseProduct_ι_comp_π
    {C : Type u₁} [Category.{v₁} C] {ι : Type w} {J : ι → Type w} [∀ i, Category.{w} (J i)]
    [HasProductsOfShape ι C] (F : ∀ i, J i ⥤ C) (c : ∀ i, Cocone (F i))
    (k : ∀ i, J i) (s : ι) :
    (coconePointwiseProduct c).ι.app k ≫ Limits.Pi.π (fun i ↦ (c i).pt) s =
      Limits.Pi.π (fun i ↦ (F i).obj (k i)) s ≫ (c s).ι.app (k s) :=
  (Category.assoc (Limits.Pi.map fun i ↦ (c i).ι.app (k i))
      (𝟙 (∏ᶜ fun i ↦ (c i).pt)) (Limits.Pi.π (fun i ↦ (c i).pt) s)).trans
    ((congrArg (Limits.Pi.map (fun i ↦ (c i).ι.app (k i)) ≫ ·)
        (Category.id_comp (Limits.Pi.π (fun i ↦ (c i).pt) s))).trans
      (Limits.Pi.map_π (fun i ↦ (c i).ι.app (k i)) s))

private lemma reflectsCoconePointwiseProductIso_w
    {C : Type u₁} [Category.{v₁} C] {D : Type u} [Category.{v} D]
    (G : C ⥤ D) {ι : Type w} {J : ι → Type w} [∀ i, Category.{w} (J i)]
    [HasProductsOfShape ι C] [HasProductsOfShape ι D]
    [PreservesLimitsOfShape (Discrete ι) G] (F : ∀ i, J i ⥤ C) (c : ∀ i, Cocone (F i))
    (k : ∀ i, J i) :
    (G.mapCocone (coconePointwiseProduct c)).ι.app k ≫
        (PreservesProduct.iso G fun i ↦ (c i).pt).hom =
      ((Cocone.precompose (reflectsPointwiseProductIso G F).hom).obj
        (coconePointwiseProduct (fun i ↦ G.mapCocone (c i)))).ι.app k := by
  refine Limits.Pi.hom_ext _ _ fun s ↦ ?_
  have hL : (G.map ((coconePointwiseProduct c).ι.app k) ≫
        (PreservesProduct.iso G fun i ↦ (c i).pt).hom) ≫
        Limits.Pi.π (fun i ↦ G.obj (c i).pt) s =
      G.map (Limits.Pi.π (fun i ↦ (F i).obj (k i)) s) ≫ G.map ((c s).ι.app (k s)) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (G.map ((coconePointwiseProduct c).ι.app k) ≫ ·)
          (piComparison_comp_π _ _ s)).trans <|
        (G.map_comp _ _).symm.trans <|
          (congrArg G.map (coconePointwiseProduct_ι_comp_π F c k s)).trans (G.map_comp _ _)
  have hR : (piComparison G (fun i ↦ (F i).obj (k i)) ≫
        (coconePointwiseProduct fun i ↦ G.mapCocone (c i)).ι.app k) ≫
        Limits.Pi.π (fun i ↦ G.obj (c i).pt) s =
      G.map (Limits.Pi.π (fun i ↦ (F i).obj (k i)) s) ≫ G.map ((c s).ι.app (k s)) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (piComparison G (fun i ↦ (F i).obj (k i)) ≫ ·)
          (coconePointwiseProduct_ι_comp_π (fun i ↦ F i ⋙ G)
            (fun i ↦ G.mapCocone (c i)) k s)).trans (piComparison_comp_π_assoc _ _ s _)
  exact hL.trans hR.symm

private def reflectsCoconePointwiseProductIso
    {C : Type u₁} [Category.{v₁} C] {D : Type u} [Category.{v} D]
    (G : C ⥤ D) {ι : Type w} {J : ι → Type w} [∀ i, Category.{w} (J i)]
    [HasProductsOfShape ι C] [HasProductsOfShape ι D]
    [PreservesLimitsOfShape (Discrete ι) G] (F : ∀ i, J i ⥤ C) (c : ∀ i, Cocone (F i)) :
    G.mapCocone (coconePointwiseProduct c) ≅
      (Cocone.precompose (reflectsPointwiseProductIso G F).hom).obj
        (coconePointwiseProduct (fun i ↦ G.mapCocone (c i))) :=
  Cocone.ext (PreservesProduct.iso G (fun i ↦ (c i).pt))
    (reflectsCoconePointwiseProductIso_w G F c)

private lemma isIPCOfShape_of_reflects
    {C : Type u₁} [Category.{v₁} C] {D : Type u} [Category.{v} D]
    (G : C ⥤ D) (ι : Type w)
    [HasProductsOfShape ι C] [HasProductsOfShape ι D]
    [PreservesLimitsOfShape (Discrete ι) G]
    [PreservesFilteredColimitsOfSize.{w, w} G]
    [ReflectsFilteredColimitsOfSize.{w, w} G]
    [IsIPCOfShape.{w} ι D] :
    IsIPCOfShape.{w} ι C where
  nonempty_isColimit J _ _ F c hc := by
    let _ := isFiltered_pi J
    have hcG : ∀ i, IsColimit (G.mapCocone (c i)) := fun i ↦ isColimitOfPreserves G (hc i)
    obtain ⟨hD⟩ := IsIPCOfShape.nonempty_isColimit (c := fun i ↦ G.mapCocone (c i)) hcG
    have hD' : IsColimit ((Cocone.precompose (reflectsPointwiseProductIso G F).hom).obj
        (coconePointwiseProduct (fun i ↦ G.mapCocone (c i)))) :=
      (IsColimit.precomposeHomEquiv (reflectsPointwiseProductIso G F) _).symm hD
    have hG : IsColimit (G.mapCocone (coconePointwiseProduct c)) :=
      IsColimit.ofIsoColimit hD' (reflectsCoconePointwiseProductIso G F c).symm
    exact ⟨isColimitOfReflects G hG⟩

end IPCTypeAndTransfer

section CondensedAB6

/-- `ModuleCat.{u + 1} R` admits `w`-small products whenever `w ≤ u + 1`. -/
lemma moduleCat_hasProducts (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    HasProducts.{w} (ModuleCat.{u + 1} R) :=
  fun _ ↦ @ModuleCat.hasLimitsOfShape _ _ _ _ (UnivLE.small _)

/-- `ModuleCat.{u + 1} R` admits `w`-small colimits whenever `w ≤ u + 1`. -/
lemma moduleCat_hasColimitsOfSize (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    HasColimitsOfSize.{w, w} (ModuleCat.{u + 1} R) :=
  ⟨fun J _ ↦ by
    have : HasColimitsOfShape J AddCommGrpCat.{u + 1} := addCommGrp_hasColimitsOfShape J
    exact @ModuleCat.hasColimitsOfShape _ _ J _ _⟩

/-- `ModuleCat.{u + 1} R` admits `w`-small filtered colimits whenever `w ≤ u + 1`. -/
lemma moduleCat_hasFilteredColimits (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    HasFilteredColimitsOfSize.{w, w} (ModuleCat.{u + 1} R) :=
  have : HasColimitsOfSize.{w, w} (ModuleCat.{u + 1} R) := moduleCat_hasColimitsOfSize R
  inferInstance

/-- `ModuleCat.{u + 1} R` satisfies `IsIPC.{w}` whenever `w ≤ u + 1`. -/
theorem moduleCat_isIPC (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    have : HasProducts.{w} (ModuleCat.{u + 1} R) := moduleCat_hasProducts R
    have : HasFilteredColimitsOfSize.{w, w} (ModuleCat.{u + 1} R) :=
      moduleCat_hasFilteredColimits R
    IsIPC.{w} (ModuleCat.{u + 1} R) := by
  have := moduleCat_hasProducts R
  have := moduleCat_hasFilteredColimits R
  have := types_hasProducts.{w, u + 1}
  have : HasFilteredColimitsOfSize.{w, w} (Type (u + 1)) := inferInstance
  have : IsIPC.{w} (Type (u + 1)) := types_isIPC_of_univLE
  have : PreservesLimitsOfSize.{0, w} (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    ModuleCat.forget_preservesLimitsOfSize
  have : PreservesFilteredColimitsOfSize.{w, w}
      (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_of_univLE (CategoryTheory.forget (ModuleCat.{u + 1} R))
  have : ReflectsFilteredColimitsOfSize.{w, w}
      (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    ⟨fun J _ _ ↦ ⟨reflectsColimit_of_reflectsIsomorphisms _ _⟩⟩
  refine ⟨fun ι ↦ ?_⟩
  have : IsIPCOfShape.{w} ι (Type (u + 1)) := IsIPC.isIPCOfShape ι
  exact isIPCOfShape_of_reflects (CategoryTheory.forget (ModuleCat.{u + 1} R)) ι

private lemma extensiveSheaf_hasProducts (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    HasProducts.{w} (Sheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R)) :=
  fun ι ↦
    have : HasLimitsOfShape (Discrete ι) (ModuleCat.{u + 1} R) := moduleCat_hasProducts R ι
    inferInstance

private lemma extensiveSheaf_hasFilteredColimits (R : Type (u + 1)) [Ring R]
    [UnivLE.{w, u + 1}] :
    HasFilteredColimitsOfSize.{w, w}
      (Sheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R)) :=
  ⟨fun J _ _ ↦ ⟨fun {F} ↦ by
    have : HasColimitsOfSize.{w, w} (ModuleCat.{u + 1} R) := moduleCat_hasColimitsOfSize R
    have : CreatesColimit F (sheafToPresheaf (extensiveTopology Stonean.{u}) _) :=
      Sheaf.createsColimitOfIsSheaf F fun c hc ↦ by
        let i : c.pt ≅ (F ⋙ sheafToPresheaf _ _).flip ⋙ colim :=
          hc.coconePointUniqueUpToIso (pointwiseIsColimit _)
        rw [Presheaf.isSheaf_of_iso_iff i]
        exact isSheaf_pointwiseColimit F
    exact hasColimit_of_created F (sheafToPresheaf (extensiveTopology Stonean.{u}) _)⟩⟩

private lemma extensiveSheaf_isIPC (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    have : HasProducts.{w} (Sheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R)) :=
      extensiveSheaf_hasProducts R
    have : HasFilteredColimitsOfSize.{w, w}
        (Sheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R)) :=
      extensiveSheaf_hasFilteredColimits R
    IsIPC.{w} (Sheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R)) := by
  have := moduleCat_hasProducts R
  have := moduleCat_hasFilteredColimits R
  have : IsIPC.{w} (ModuleCat.{u + 1} R) := moduleCat_isIPC R
  have : HasProducts.{w} (Stonean.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} R) := inferInstance
  have : HasFilteredColimitsOfSize.{w, w} (Stonean.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} R) := inferInstance
  have : IsIPC.{w} (Stonean.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} R) := inferInstance
  have := extensiveSheaf_hasProducts R
  have := extensiveSheaf_hasFilteredColimits R
  have : HasColimitsOfSize.{w, w} (ModuleCat.{u + 1} R) := moduleCat_hasColimitsOfSize R
  let G := sheafToPresheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R)
  have : PreservesLimitsOfSize.{0, w} G :=
    ⟨fun {J} _ ↦
      have : HasLimitsOfShape J (ModuleCat.{u + 1} R) :=
        @ModuleCat.hasLimitsOfShape _ _ _ _ (UnivLE.small _)
      inferInstance⟩
  have : PreservesFilteredColimitsOfSize.{w, w} G :=
    ⟨fun J _ _ ↦ inferInstance⟩
  have : ReflectsFilteredColimitsOfSize.{w, w} G :=
    ⟨fun J _ _ ↦ ⟨reflectsColimit_of_reflectsIsomorphisms _ _⟩⟩
  refine ⟨fun ι ↦ ?_⟩
  have : IsIPCOfShape.{w} ι (Stonean.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} R) := IsIPC.isIPCOfShape ι
  exact isIPCOfShape_of_reflects G ι

/-- `CondensedMod.{u} R` admits `w`-small products whenever `w ≤ u + 1`. -/
lemma condensedMod_hasProducts (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    HasProducts.{w} (CondensedMod.{u} R) :=
  fun ι ↦
    have : HasLimitsOfShape (Discrete ι) (ModuleCat.{u + 1} R) := moduleCat_hasProducts R ι
    inferInstance

/-- `CondensedMod.{u} R` admits `w`-small filtered colimits whenever `w ≤ u + 1`. -/
lemma condensedMod_hasFilteredColimits (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    HasFilteredColimitsOfSize.{w, w} (CondensedMod.{u} R) :=
  have : HasColimitsOfSize.{w, w} (ModuleCat.{u + 1} R) := moduleCat_hasColimitsOfSize R
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- `CondensedMod.{u} R` satisfies `IsIPC.{w}` (filtered colimits commute with arbitrary
products) whenever `w ≤ u + 1` (covering both `w = u` and `w = u + 1`). -/
theorem condensedMod_isIPC (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    have : HasProducts.{w} (CondensedMod.{u} R) := condensedMod_hasProducts R
    have : HasFilteredColimitsOfSize.{w, w} (CondensedMod.{u} R) :=
      condensedMod_hasFilteredColimits R
    IsIPC.{w} (CondensedMod.{u} R) := by
  have := condensedMod_hasProducts R
  have := condensedMod_hasFilteredColimits R
  have := extensiveSheaf_hasProducts R
  have := extensiveSheaf_hasFilteredColimits R
  have : IsIPC.{w} (Sheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R)) :=
    extensiveSheaf_isIPC R
  let e := AbExactness.condensedModEquivExtensiveStonean R
  have : PreservesFilteredColimitsOfSize.{w, w} e.functor :=
    ⟨fun J _ _ ↦ inferInstance⟩
  have : ReflectsFilteredColimitsOfSize.{w, w} e.functor :=
    ⟨fun J _ _ ↦ ⟨reflectsColimit_of_reflectsIsomorphisms _ _⟩⟩
  refine ⟨fun ι ↦ ?_⟩
  have : IsIPCOfShape.{w} ι (Sheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R)) :=
    IsIPC.isIPCOfShape ι
  exact isIPCOfShape_of_reflects e.functor ι

/-- `CondensedMod.{u} R` satisfies Grothendieck's axiom `AB6` at size `w` whenever `w ≤ u + 1`. -/
theorem condensedMod_isAB6 (R : Type (u + 1)) [Ring R] [UnivLE.{w, u + 1}] :
    have : HasProducts.{w} (CondensedMod.{u} R) := condensedMod_hasProducts R
    have : HasFilteredColimitsOfSize.{w, w} (CondensedMod.{u} R) :=
      condensedMod_hasFilteredColimits R
    IsAB6.{w} (CondensedMod.{u} R) := by
  have := condensedMod_hasProducts R
  have := condensedMod_hasFilteredColimits R
  exact (isAB6_iff_isIPC (CondensedMod.{u} R)).mpr (condensedMod_isIPC R)

/-- `CondensedMod.{u} R` satisfies Grothendieck's axioms `AB3`, `AB3*`, `AB4`, `AB4*`, `AB5`,
and `AB6`, together with preservation of short exact sequences under arbitrary products,
arbitrary coproducts, and filtered colimits. -/
theorem condensedMod_arbitraryProduct_colimit_exact (R : Type (u + 1)) [Ring R] :
    IsAB3 (CondensedMod.{u} R) ∧ IsAB3Star (CondensedMod.{u} R) ∧
    AB4 (CondensedMod.{u} R) ∧ AB4Star (CondensedMod.{u} R) ∧
    AB5 (CondensedMod.{u} R) ∧ IsIPC.{u + 1} (CondensedMod.{u} R) ∧
    IsAB6.{u + 1} (CondensedMod.{u} R) ∧
    (∀ {ι : Type (u + 1)} (C : ShortComplex (Discrete ι ⥤ CondensedMod.{u} R)),
      C.ShortExact → (C.map lim).ShortExact) ∧
    (∀ {ι : Type (u + 1)} (C : ShortComplex (Discrete ι ⥤ CondensedMod.{u} R)),
      C.ShortExact → (C.map colim).ShortExact) ∧
    (∀ {J : Type (u + 1)} [Category.{u + 1} J] [IsFiltered J]
      (C : ShortComplex (J ⥤ CondensedMod.{u} R)), C.ShortExact → (C.map colim).ShortExact) :=
  ⟨⟨⟨inferInstance⟩, inferInstanceAs (HasColimits (CondensedMod.{u} R))⟩,
   ⟨⟨inferInstance⟩, inferInstanceAs (HasLimits (CondensedMod.{u} R))⟩,
   inferInstance, inferInstance, inferInstance, condensedMod_isIPC R, condensedMod_isAB6 R,
   fun C hC ↦ AbExactness.shortExact_lim_discrete R C hC,
   fun C hC ↦ AbExactness.shortExact_colim_discrete R C hC,
   fun C hC ↦ AbExactness.shortExact_colim_filtered R C hC⟩

/-- `CondensedAb.{u}` satisfies Grothendieck's axioms `AB3`, `AB3*`, `AB4`, `AB4*`, `AB5`, and
`AB6` simultaneously, with exactness of products, coproducts, and filtered colimits. -/
theorem condensedAb_arbitraryProduct_colimit_exact :
    IsAB3 CondensedAb.{u} ∧ IsAB3Star CondensedAb.{u} ∧
    AB4 CondensedAb.{u} ∧ AB4Star CondensedAb.{u} ∧
    AB5 CondensedAb.{u} ∧ IsIPC.{u + 1} CondensedAb.{u} ∧
    IsAB6.{u + 1} CondensedAb.{u} ∧
    (∀ {ι : Type (u + 1)} (C : ShortComplex (Discrete ι ⥤ CondensedAb.{u})),
      C.ShortExact → (C.map lim).ShortExact) ∧
    (∀ {ι : Type (u + 1)} (C : ShortComplex (Discrete ι ⥤ CondensedAb.{u})),
      C.ShortExact → (C.map colim).ShortExact) ∧
    (∀ {J : Type (u + 1)} [Category.{u + 1} J] [IsFiltered J]
      (C : ShortComplex (J ⥤ CondensedAb.{u})), C.ShortExact → (C.map colim).ShortExact) :=
  condensedMod_arbitraryProduct_colimit_exact (ULift.{u + 1} ℤ)

end CondensedAB6

/-! ### Part 3: Hom from `ℤ[S]` and `R[S]` to Discrete Condensed Modules = Locally Constant Maps -/

section DiscreteLocallyConstantHom

variable (R : Type (u + 1)) [Ring R]

/-- Canonical additive equivalence `Hom(R[S], M_lc) ≃+ LocallyConstant S M`. -/
def condensedModLocallyConstantHomEquiv (S : CompHaus.{u}) (M : ModuleCat.{u + 1} R) :
    ((Condensed.free R).obj S.toCondensed ⟶
      (CondensedMod.LocallyConstant.functor R).obj M) ≃+ LocallyConstant S M :=
  AbExactness.freeCondensedModAdjunctionAddEquiv R S
    ((CondensedMod.LocallyConstant.functor R).obj M)

/-- Canonical `ℤ`-linear equivalence `Hom(R[S], M_lc) ≃ₗ[ℤ] LocallyConstant S M`. -/
def condensedModLocallyConstantHomIntLinearEquiv (S : CompHaus.{u}) (M : ModuleCat.{u + 1} R) :
    ((Condensed.free R).obj S.toCondensed ⟶
      (CondensedMod.LocallyConstant.functor R).obj M) ≃ₗ[ℤ] LocallyConstant S M :=
  (condensedModLocallyConstantHomEquiv R S M).toIntLinearEquiv

/-- Canonical additive equivalence `Hom(R[S], M_disc) ≃+ LocallyConstant S M`. -/
def condensedModDiscreteHomEquiv (S : CompHaus.{u}) (M : ModuleCat.{u + 1} R) :
    ((Condensed.free R).obj S.toCondensed ⟶
      (Condensed.discrete (ModuleCat.{u + 1} R)).obj M) ≃+ LocallyConstant S M :=
  AddEquiv.trans
    { toFun := fun f ↦ f ≫ (CondensedMod.LocallyConstant.functorIsoDiscrete R).inv.app M
      invFun := fun g ↦ g ≫ (CondensedMod.LocallyConstant.functorIsoDiscrete R).hom.app M
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _ }
    (condensedModLocallyConstantHomEquiv R S M)

/-- Canonical `ℤ`-linear equivalence `Hom(R[S], M_disc) ≃ₗ[ℤ] LocallyConstant S M`. -/
def condensedModDiscreteHomIntLinearEquiv (S : CompHaus.{u}) (M : ModuleCat.{u + 1} R) :
    ((Condensed.free R).obj S.toCondensed ⟶
      (Condensed.discrete (ModuleCat.{u + 1} R)).obj M) ≃ₗ[ℤ] LocallyConstant S M :=
  (condensedModDiscreteHomEquiv R S M).toIntLinearEquiv

variable {R}

@[simp]
theorem condensedModLocallyConstantHomEquiv_comp_right (S : CompHaus.{u})
    {M N : ModuleCat.{u + 1} R}
    (f : (Condensed.free R).obj S.toCondensed ⟶
      (CondensedMod.LocallyConstant.functor R).obj M) (ψ : M ⟶ N) :
    condensedModLocallyConstantHomEquiv R S N
      (f ≫ (CondensedMod.LocallyConstant.functor R).map ψ) =
      (condensedModLocallyConstantHomEquiv R S M f).map ψ := by
  change AbExactness.freeCondensedModAdjunctionAddEquiv R S
      ((CondensedMod.LocallyConstant.functor R).obj N)
      (f ≫ (CondensedMod.LocallyConstant.functor R).map ψ) =
    ((CondensedMod.LocallyConstant.functor R).map ψ).hom.app ⟨S⟩
      (AbExactness.freeCondensedModAdjunctionAddEquiv R S
        ((CondensedMod.LocallyConstant.functor R).obj M) f)
  rw [AbExactness.freeCondensedModAdjunctionAddEquiv_apply,
    AbExactness.freeCondensedModAdjunctionAddEquiv_apply]
  exact AbExactness.freeCondensedModAdjunctionHomEquiv_comp_right R S f
    ((CondensedMod.LocallyConstant.functor R).map ψ)

@[simp]
theorem condensedModLocallyConstantHomEquiv_comp_left {S T : CompHaus.{u}} (φ : S ⟶ T)
    (M : ModuleCat.{u + 1} R)
    (f : (Condensed.free R).obj T.toCondensed ⟶
      (CondensedMod.LocallyConstant.functor R).obj M) :
    condensedModLocallyConstantHomEquiv R S M
      ((Condensed.free R).map (compHausToCondensed.map φ) ≫ f) =
      (condensedModLocallyConstantHomEquiv R T M f).comap φ.hom.hom := by
  change AbExactness.freeCondensedModAdjunctionAddEquiv R S
      ((CondensedMod.LocallyConstant.functor R).obj M)
      ((Condensed.free R).map (compHausToCondensed.map φ) ≫ f) =
    ((CondensedMod.LocallyConstant.functor R).obj M).obj.map ⟨φ⟩
      (AbExactness.freeCondensedModAdjunctionAddEquiv R T
        ((CondensedMod.LocallyConstant.functor R).obj M) f)
  rw [AbExactness.freeCondensedModAdjunctionAddEquiv_apply,
    AbExactness.freeCondensedModAdjunctionAddEquiv_apply]
  exact AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R φ
    ((CondensedMod.LocallyConstant.functor R).obj M) f

@[simp]
theorem condensedModLocallyConstantHomEquiv_symm_comp_right (S : CompHaus.{u})
    {M N : ModuleCat.{u + 1} R} (g : LocallyConstant S M) (ψ : M ⟶ N) :
    (condensedModLocallyConstantHomEquiv R S M).symm g ≫
      (CondensedMod.LocallyConstant.functor R).map ψ =
      (condensedModLocallyConstantHomEquiv R S N).symm (g.map ψ) := by
  apply (condensedModLocallyConstantHomEquiv R S N).injective
  rw [condensedModLocallyConstantHomEquiv_comp_right, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

@[simp]
theorem condensedModLocallyConstantHomEquiv_symm_comp_left {S T : CompHaus.{u}} (φ : S ⟶ T)
    (M : ModuleCat.{u + 1} R) (g : LocallyConstant T M) :
    (Condensed.free R).map (compHausToCondensed.map φ) ≫
      (condensedModLocallyConstantHomEquiv R T M).symm g =
      (condensedModLocallyConstantHomEquiv R S M).symm (g.comap φ.hom.hom) := by
  apply (condensedModLocallyConstantHomEquiv R S M).injective
  rw [condensedModLocallyConstantHomEquiv_comp_left, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

theorem condensedModDiscreteHomEquiv_comp_right (S : CompHaus.{u})
    {M N : ModuleCat.{u + 1} R}
    (f : (Condensed.free R).obj S.toCondensed ⟶
      (Condensed.discrete (ModuleCat.{u + 1} R)).obj M) (ψ : M ⟶ N) :
    condensedModDiscreteHomEquiv R S N
      (f ≫ (Condensed.discrete (ModuleCat.{u + 1} R)).map ψ) =
      (condensedModDiscreteHomEquiv R S M f).map ψ := by
  dsimp [condensedModDiscreteHomEquiv]
  rw [Category.assoc, (CondensedMod.LocallyConstant.functorIsoDiscrete R).inv.naturality ψ,
    ← Category.assoc]
  exact condensedModLocallyConstantHomEquiv_comp_right S _ ψ

@[simp]
theorem condensedModDiscreteHomEquiv_comp_left {S T : CompHaus.{u}} (φ : S ⟶ T)
    (M : ModuleCat.{u + 1} R)
    (f : (Condensed.free R).obj T.toCondensed ⟶
      (Condensed.discrete (ModuleCat.{u + 1} R)).obj M) :
    condensedModDiscreteHomEquiv R S M
      ((Condensed.free R).map (compHausToCondensed.map φ) ≫ f) =
      (condensedModDiscreteHomEquiv R T M f).comap φ.hom.hom := by
  dsimp [condensedModDiscreteHomEquiv]; rw [Category.assoc]
  exact condensedModLocallyConstantHomEquiv_comp_left φ M _

theorem condensedModDiscreteHomEquiv_symm_comp_right (S : CompHaus.{u})
    {M N : ModuleCat.{u + 1} R} (g : LocallyConstant S M) (ψ : M ⟶ N) :
    (condensedModDiscreteHomEquiv R S M).symm g ≫
      (Condensed.discrete (ModuleCat.{u + 1} R)).map ψ =
      (condensedModDiscreteHomEquiv R S N).symm (g.map ψ) := by
  apply (condensedModDiscreteHomEquiv R S N).injective
  rw [condensedModDiscreteHomEquiv_comp_right, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

@[simp]
theorem condensedModDiscreteHomEquiv_symm_comp_left {S T : CompHaus.{u}} (φ : S ⟶ T)
    (M : ModuleCat.{u + 1} R) (g : LocallyConstant T M) :
    (Condensed.free R).map (compHausToCondensed.map φ) ≫
      (condensedModDiscreteHomEquiv R T M).symm g =
      (condensedModDiscreteHomEquiv R S M).symm (g.comap φ.hom.hom) := by
  apply (condensedModDiscreteHomEquiv R S M).injective
  rw [condensedModDiscreteHomEquiv_comp_left, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

theorem condensedModDiscreteHomEquiv_comp_functorIso (S : CompHaus.{u})
    (M : ModuleCat.{u + 1} R)
    (f : (Condensed.free R).obj S.toCondensed ⟶
      (CondensedMod.LocallyConstant.functor R).obj M) :
    condensedModDiscreteHomEquiv R S M
      (f ≫ (CondensedMod.LocallyConstant.functorIsoDiscrete R).hom.app M) =
      condensedModLocallyConstantHomEquiv R S M f := by
  dsimp [condensedModDiscreteHomEquiv]; simp

/-- Canonical `@[simp]` bridge identifying `Hom(ℤ[S], M_disc)` with `Hom(ℤ[S], M_lc)`. -/
@[simp]
theorem condensedAb_discreteHom_localConstant_simp (S : CompHaus.{u})
    (M : ModuleCat.{u + 1} (ULift.{u + 1} ℤ))
    (f : (Condensed.free (ULift.{u + 1} ℤ)).obj S.toCondensed ⟶
      (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj M) :
    condensedModDiscreteHomEquiv (ULift.{u + 1} ℤ) S M
      (f ≫ (CondensedMod.LocallyConstant.functorIsoDiscrete (ULift.{u + 1} ℤ)).hom.app M) =
      condensedModLocallyConstantHomEquiv (ULift.{u + 1} ℤ) S M f :=
  condensedModDiscreteHomEquiv_comp_functorIso S M f

end DiscreteLocallyConstantHom

/-! ### Part 4: Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The two-point discrete `Stonean` space `Fin 2`. -/
def twoPointStonean : Stonean.{u} := Stonean.mkFinite (ULift.{u} (Fin 2))

/-- The one-point discrete `Stonean` space `*`. -/
def pointStonean : Stonean.{u} := Stonean.mkFinite (ULift.{u} PUnit)

private lemma freeAb_not_isZero_of_nonempty (S : Stonean.{u}) [Nonempty S] :
    ¬ IsZero ((Condensed.freeAb.{u}).obj S.toCondensed) := by
  intro hzero
  let Zmod := ModuleCat.of (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ)
  let Zlc : CondensedAb.{u} := (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj Zmod
  let φ : (Condensed.free (ULift.{u + 1} ℤ)).obj S.compHaus.toCondensed ⟶ Zlc :=
    (condensedModLocallyConstantHomEquiv (ULift.{u + 1} ℤ) S.compHaus Zmod).symm
      (LocallyConstant.const S.compHaus (ULift.up (1 : ℤ)))
  have h0 : φ = 0 := hzero.eq_of_src _ _
  have hev := congr_arg
    (condensedModLocallyConstantHomEquiv (ULift.{u + 1} ℤ) S.compHaus Zmod) h0
  rw [AddEquiv.apply_symm_apply, map_zero] at hev
  exact one_ne_zero (congr_arg
    (fun f : LocallyConstant S.compHaus Zmod ↦ (f (Classical.arbitrary S)).down) hev)

/-- Concrete non-zero compact projective generators `ℤ[Fin 2]` and `ℤ[*]` in `CondensedAb.{u}`. -/
theorem freeAb_twoPoint_and_point_nonZero_compactProjective :
    ¬ IsZero ((Condensed.freeAb.{u}).obj (twoPointStonean.{u}).toCondensed) ∧
    Projective ((Condensed.freeAb.{u}).obj (twoPointStonean.{u}).toCondensed) ∧
    IsFinitelyPresentable.{u + 1} ((Condensed.freeAb.{u}).obj (twoPointStonean.{u}).toCondensed) ∧
    ¬ IsZero ((Condensed.freeAb.{u}).obj (pointStonean.{u}).toCondensed) ∧
    Projective ((Condensed.freeAb.{u}).obj (pointStonean.{u}).toCondensed) := by
  have : Nonempty (twoPointStonean.{u}) := ⟨(ULift.up (0 : Fin 2) : ULift.{u} (Fin 2))⟩
  have : Nonempty (pointStonean.{u}) := ⟨(ULift.up PUnit.unit : ULift.{u} PUnit)⟩
  exact ⟨freeAb_not_isZero_of_nonempty twoPointStonean, freeAbStonean_projective twoPointStonean,
    freeAbStonean_isFinitelyPresentable twoPointStonean, freeAb_not_isZero_of_nonempty pointStonean,
    freeAbStonean_projective pointStonean⟩

/-- Explicit computation `Hom(ℤ[Fin 2], ℤ_disc) ≃+ ℤ × ℤ`. -/
def freeAbTwoPointDiscreteHomEquivIntProd :
    ((Condensed.freeAb.{u}).obj (twoPointStonean.{u}).toCondensed ⟶
      (Condensed.discrete (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))).obj
        (ModuleCat.of (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ))) ≃+
      (ULift.{u + 1} ℤ × ULift.{u + 1} ℤ) :=
  let Zmod := ModuleCat.of (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ)
  let evalPair : LocallyConstant (twoPointStonean.{u}).compHaus Zmod ≃+
      (ULift.{u + 1} ℤ × ULift.{u + 1} ℤ) :=
    { toFun := fun g ↦ (g (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)),
        g (ULift.up (1 : Fin 2) : ULift.{u} (Fin 2)))
      invFun := fun p ↦
        let fn : ULift.{u} (Fin 2) → Zmod := fun x ↦ if x.down = 0 then p.1 else p.2
        ⟨fn, @IsLocallyConstant.of_discrete (ULift.{u} (Fin 2)) Zmod _
          (inferInstance : DiscreteTopology (ULift.{u} (Fin 2))) fn⟩
      left_inv := fun g ↦ by ext x; rcases (x : ULift.{u} (Fin 2)) with ⟨i⟩; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> rfl
      map_add' := fun _ _ ↦ rfl }
  (condensedModDiscreteHomEquiv (ULift.{u + 1} ℤ) (twoPointStonean.{u}).compHaus Zmod).trans
    evalPair

/-- Non-trivial rank-2 witness in `Hom(ℤ[Fin 2], ℤ_disc)`: two `ℤ`-linearly independent
distinct non-zero morphisms. -/
private theorem freeAbTwoPoint_discreteHom_rankTwo_witness :
    ∃ e₀ e₁ : ((Condensed.freeAb.{u}).obj (twoPointStonean.{u}).toCondensed ⟶
      (Condensed.discrete (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))).obj
        (ModuleCat.of (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ))),
      e₀ ≠ 0 ∧ e₁ ≠ 0 ∧ e₀ ≠ e₁ ∧
      (∀ a b : ℤ, a • e₀ + b • e₁ = 0 → a = 0 ∧ b = 0) := by
  let E := freeAbTwoPointDiscreteHomEquivIntProd.{u}
  refine ⟨E.symm (ULift.up 1, ULift.up 0), E.symm (ULift.up 0, ULift.up 1), ?_, ?_, ?_, ?_⟩
  · intro h; have h1 := congr_arg (fun x ↦ (E x).1.down) h
    rw [AddEquiv.apply_symm_apply, map_zero] at h1; exact one_ne_zero h1
  · intro h; have h1 := congr_arg (fun x ↦ (E x).2.down) h
    rw [AddEquiv.apply_symm_apply, map_zero] at h1; exact one_ne_zero h1
  · intro h; have h1 := congr_arg (fun x ↦ (E x).1.down) h
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h1; exact one_ne_zero h1
  · intro a b hab
    have h1 := congr_arg (fun x ↦ (E x).1.down) hab
    have h2 := congr_arg (fun x ↦ (E x).2.down) hab
    rw [map_add, map_zsmul, map_zsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      map_zero] at h1 h2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, ULift.add_down,
      ULift.smul_down, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩

private abbrev witnessZDisc : CondensedAb.{u} :=
  (Condensed.discrete (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))).obj
    (ModuleCat.of (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ))

private def seqWitnessFunctor : ULift.{u + 1} ℕ ⥤ CondensedAb.{u} where
  obj n := if n.down = 0 then 0 else witnessZDisc.{u}
  map {n m} h :=
    if hn : n.down = 0 then 0 else
      if hm : m.down = 0 then False.elim (hn (Nat.eq_zero_of_le_zero (hm ▸ h.down.down)))
      else eqToHom (by simp [hn, hm])
  map_id n := by
    by_cases hn : n.down = 0
    · simp only [hn, ↓reduceDIte]
      have h0 : IsZero (if n.down = 0 then (0 : CondensedAb.{u}) else witnessZDisc.{u}) := by
        simp [hn, Limits.isZero_zero]
      exact h0.eq_of_src _ _
    · simp [hn]
  map_comp {a b c} f g := by
    by_cases ha : a.down = 0
    · simp only [ha, ↓reduceDIte]
      have h0 : IsZero (if a.down = 0 then (0 : CondensedAb.{u}) else witnessZDisc.{u}) := by
        simp [ha, Limits.isZero_zero]
      exact h0.eq_of_src _ _
    · have hb : b.down ≠ 0 := fun h ↦ ha (Nat.eq_zero_of_le_zero (h ▸ f.down.down))
      have hc : c.down ≠ 0 := fun h ↦ hb (Nat.eq_zero_of_le_zero (h ▸ g.down.down))
      simp [ha, hb, hc]

private lemma seqWitnessFunctor_obj_succ (n : ℕ) :
    seqWitnessFunctor.{u}.obj (ULift.up (n + 1)) = witnessZDisc.{u} := by simp [seqWitnessFunctor]

/-- Non-trivial infinite-product filtered-colimit `AB6` witness in `CondensedAb.{u}`. -/
private theorem condensedAb_ab6_infiniteProduct_witness :
    let ι := ULift.{u + 1} ℕ
    let J : ι → Type (u + 1) := fun _ ↦ ULift.{u + 1} ℕ
    let _ := isFiltered_pi J
    ∃ (F : ∀ i : ι, J i ⥤ CondensedAb.{u}),
      IsZero ((pointwiseProduct F).obj (fun _ ↦ ULift.up 0)) ∧
      ¬ IsZero ((pointwiseProduct F).obj (fun _ ↦ ULift.up 1)) ∧
      IsIso (colimitPointwiseProductToProductColimit F) ∧
      ¬ IsZero (colimit (pointwiseProduct F)) ∧
      ¬ IsZero (∏ᶜ fun i ↦ colimit (F i)) := by
  let ι := ULift.{u + 1} ℕ
  let J : ι → Type (u + 1) := fun _ ↦ ULift.{u + 1} ℕ
  let F : ∀ i : ι, J i ⥤ CondensedAb.{u} := fun _ ↦ seqWitnessFunctor.{u}
  let _ := isFiltered_pi J
  have hiso : IsIso (colimitPointwiseProductToProductColimit F) :=
    condensedMod_isAB6 (ULift.{u + 1} ℤ) ι J F
  let Zmod := ModuleCat.of (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ)
  have hZdisc_nzero : ¬ IsZero witnessZDisc.{u} := by
    intro hzZ
    let φ : (Condensed.free (ULift.{u + 1} ℤ)).obj (pointStonean.{u}).compHaus.toCondensed ⟶
        witnessZDisc.{u} :=
      (condensedModDiscreteHomEquiv (ULift.{u + 1} ℤ) (pointStonean.{u}).compHaus Zmod).symm
        (LocallyConstant.const _ (ULift.up 1))
    have hφ0 : φ = 0 := hzZ.eq_of_tgt _ _
    have hev := congr_arg
      (condensedModDiscreteHomEquiv (ULift.{u + 1} ℤ) (pointStonean.{u}).compHaus Zmod) hφ0
    rw [AddEquiv.apply_symm_apply, map_zero] at hev
    exact one_ne_zero (congr_arg
      (fun g : LocallyConstant (pointStonean.{u}).compHaus Zmod ↦
        (g (ULift.up PUnit.unit : ULift.{u} PUnit)).down) hev)
  have hcol_nzero : ¬ IsZero (colimit (seqWitnessFunctor.{u})) := by
    intro hz
    let c : Cocone (seqWitnessFunctor.{u}) :=
      { pt := witnessZDisc.{u}
        ι :=
          { app := fun n ↦
              if hn : n.down = 0 then (0 : seqWitnessFunctor.{u}.obj n ⟶ witnessZDisc.{u})
              else eqToHom (by simp [seqWitnessFunctor, hn])
            naturality := fun {n m} h ↦ by
              by_cases hn : n.down = 0
              · simp only [hn, ↓reduceDIte, Functor.const_obj_obj, Functor.const_obj_map,
                  Category.comp_id]
                have hz0 : IsZero (seqWitnessFunctor.{u}.obj n) := by
                  simp [seqWitnessFunctor, hn, Limits.isZero_zero]
                exact hz0.eq_of_src _ _
              · have hm : m.down ≠ 0 := fun hm0 ↦ hn (Nat.eq_zero_of_le_zero (hm0 ▸ h.down.down))
                simp only [seqWitnessFunctor, hn, ↓reduceDIte, hm, Functor.const_obj_obj,
                  Functor.const_obj_map, Category.comp_id]
                exact eqToHom_trans _ _ } }
    have hid : (colimit.desc (seqWitnessFunctor.{u}) c) = 0 := hz.eq_of_src _ _
    have hfac := colimit.ι_desc c (ULift.up 1); rw [hid, comp_zero] at hfac
    have hc1 : c.ι.app (ULift.up 1) = eqToHom (seqWitnessFunctor_obj_succ 0) := by simp [c]
    have heq0 : eqToHom (seqWitnessFunctor_obj_succ.{u} 0) = 0 := hc1.symm.trans hfac.symm
    have hid0 : 𝟙 witnessZDisc.{u} = 0 := by
      simpa using congr_arg (fun k ↦ eqToHom (seqWitnessFunctor_obj_succ.{u} 0).symm ≫ k) heq0
    exact hZdisc_nzero ((IsZero.iff_id_eq_zero _).mpr hid0)
  have hj0 : IsZero ((pointwiseProduct F).obj (fun _ ↦ ULift.up 0)) := by
    rw [IsZero.iff_id_eq_zero]; apply Limits.Pi.hom_ext; intro i
    have h0 : IsZero ((F i).obj (ULift.up 0)) := by
      change IsZero (0 : CondensedAb.{u}); exact Limits.isZero_zero _
    exact h0.eq_of_tgt _ _
  have hj1 : ¬ IsZero ((pointwiseProduct F).obj (fun _ ↦ ULift.up 1)) := by
    intro hz
    let g1 : (F (ULift.up 0)).obj (ULift.up 1) ⟶ ∏ᶜ fun i ↦ (F i).obj (ULift.up 1) :=
      Limits.Pi.lift fun i ↦ if hi : i = ULift.up 0 then eqToHom (by subst hi; rfl) else 0
    have hsec : g1 ≫ Limits.Pi.π (fun i ↦ (F i).obj (ULift.up 1)) (ULift.up 0) = 𝟙 _ := by
      dsimp [g1]; rw [Limits.Pi.lift_comp_π]; simp
    have hz1 : g1 = 0 := hz.eq_of_tgt _ _; rw [hz1, zero_comp] at hsec
    have hzobj : IsZero ((F (ULift.up 0)).obj (ULift.up 1)) :=
      (IsZero.iff_id_eq_zero _).mpr hsec.symm
    have hzobj' : IsZero witnessZDisc.{u} := by rwa [← seqWitnessFunctor_obj_succ 0]
    exact hZdisc_nzero hzobj'
  have hprod_nzero : ¬ IsZero (∏ᶜ fun i ↦ colimit (F i)) := by
    intro hz
    let g0 : colimit (F (ULift.up 0)) ⟶ ∏ᶜ fun i ↦ colimit (F i) :=
      Limits.Pi.lift fun i ↦ if hi : i = ULift.up 0 then eqToHom (by subst hi; rfl) else 0
    have hsec : g0 ≫ Limits.Pi.π (fun i ↦ colimit (F i)) (ULift.up 0) = 𝟙 _ := by
      dsimp [g0]; rw [Limits.Pi.lift_comp_π]; simp
    have hz0 : g0 = 0 := hz.eq_of_tgt _ _; rw [hz0, zero_comp] at hsec
    exact hcol_nzero ((IsZero.iff_id_eq_zero _).mpr hsec.symm)
  have hcolprod_nzero : ¬ IsZero (colimit (pointwiseProduct F)) := fun hz ↦
    hprod_nzero (hz.of_iso (asIso (colimitPointwiseProductToProductColimit F)).symm)
  exact ⟨F, hj0, hj1, hiso, hcolprod_nzero, hprod_nzero⟩

end NonVacuityWitnesses

end

end PaperLib.Condensed.SixFuncSolidMeasures
