/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.CondensedAb.InternallyProjective.NullSequenceGenerators
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Condensed.Light.InternallyProjective
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.Category.LightProfinite.AsLimit
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Mathlib.Topology.Instances.Int

import PaperLib.Condensed.LightCondensed.CantorTowerInternalHom.LightProfiniteHom
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.Condensed.Light.Basic
import Mathlib.Condensed.Light.EffectiveEpi
import Mathlib.Condensed.Light.Epi
import Mathlib.Condensed.Light.Functors
import Mathlib.Condensed.Light.Module
import Mathlib.Condensed.Light.Sequence
import Mathlib.Condensed.Light.TopCatAdjunction
import Mathlib.Condensed.Light.TopComparison
import Mathlib.Data.Finsupp.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Category.LightProfinite.Basic
import Mathlib.Topology.Category.LightProfinite.EffectiveEpi
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Topology.Category.Sequential
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

/-!
# Light Profinite Cantor Presentations, Metrizability, and Internal Projectivity

This file develops core foundations of Clausen--Scholze's light condensed mathematics over the
site `LightProfinite` of countable inverse limits of finite discrete sets:

1. **Sequential inverse limits, metrizability, and full faithfulness**: Every light profinite
   space `S : LightProfinite.{u}` is a sequential inverse limit of finite discrete spaces with
   surjective transition maps and projections (`lightProfinite_sequentialInverseLimit_metrizable`,
   `lightProfinite_transitionMapLE_surjective`), and is metrizable
   (`lightProfinite_metrizableSpace`). Conversely, a compact Hausdorff space is second-countable if
   and only if it is metrizable (`compactHausdorff_secondCountable_iff_metrizable`). Furthermore,
   `topCatToLightCondSet.{u}` is fully faithful on sequential spaces and compact metrizable
   spaces, reflecting homeomorphisms (`compactMetrizable_lightCondSet_iso_iff_nonempty_homeo`).
2. **Cantor presentations**: The Cantor space `ℕ → Bool` (`cantorLightProfinite`) continuously
   surjects onto every nonempty light profinite space (`cantorSpace_quotientMap_lightProfinite`)
   and every nonempty compact metrizable space (`cantorSpace_quotientMap_compactMetrizable`) as a
   topological quotient map, yielding regular and effective epimorphisms in
   `LightProfinite.{0}` and epimorphisms in `LightCondSet.{0}`.
3. **Internal projectivity and null-sequence splitting**: Over any commutative ring `R : Type`,
   `(LightCondensed.free R).obj (ℕ∪{∞}).toCondensed` (`freeNatUnionInfty_internallyProjective`,
   `convergentSequence_internallyProjective_light`) and its null-sequence direct summand
   `nullSequenceFreeModule R` are internally projective in `LightCondMod R`. For any discrete
   ring `R`, continuity on `OnePoint ℕ` is eventual constancy
   (`continuous_onePointNat_iff_eventually_const`), so `C(OnePoint ℕ, R)` splits explicitly as
   `R × (ℕ →₀ R)` and `ℕ →₀ R`, specializing to `C(ℕ∪{∞}, ℤ) ≃+ (ℕ →₀ ℤ)` and identifying the
   kernel of evaluation at `∞` with `C₀(ℕ, ℤ) ≃+ (ℕ →₀ ℤ)`.
4. **Non-vacuity and sharpness witnesses**: Concrete examples showing that `ℕ∪{∞}` is a nonempty,
   nontrivial, infinite, metrizable light profinite quotient of Cantor space, `nullSequenceFreeAb`
   is internally projective and nonzero, and `C(OnePoint ℕ, ℤ) ≃+ (ℕ →₀ ℤ)` decomposes nontrivially
   into constant and finitely supported null-sequence components.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019),
  Lectures I–II, https://www.math.uni-bonn.de/people/scholze/Condensed.pdf.
-/

public section

open CategoryTheory Limits Opposite Filter Topology TopologicalSpace
open LightProfinite LightCondensed OnePoint ZeroAtInfty
open PaperLib.Condensed.StoneanLightKakutani PaperLib.Condensed.PyknoticSixFunctors
open MonoidalCategory

namespace PaperLib.Condensed.ProfiniteLightQcqs

universe u

/-! ## Section 1: Sequential Inverse Limits, Metrizability, and Full Faithfulness -/

section SequentialLimitsAndMetrizability

/-- Every light profinite space is metrizable. -/
theorem lightProfinite_metrizableSpace (S : LightProfinite.{u}) : MetrizableSpace S :=
  PaperLib.Condensed.StoneanLightKakutani.lightProfinite_metrizable S

/-- For a compact Hausdorff space, second-countability is equivalent to metrizability. -/
theorem compactHausdorff_secondCountable_iff_metrizable (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : SecondCountableTopology X ↔ MetrizableSpace X := by
  constructor
  · intro _
    infer_instance
  · intro _
    infer_instance

/-- The sequential inverse limit of a countable diagram `ℕᵒᵖ ⥤ FintypeCat.{u}` in
`LightProfinite.{u}`. -/
noncomputable def lightProfiniteOfSequentialFintypeDiagram (D : ℕᵒᵖ ⥤ FintypeCat.{u}) :
    LightProfinite.{u} :=
  Limits.limit (D ⋙ FintypeCat.toLightProfinite.{u})

theorem lightProfiniteOfSequentialFintypeDiagram_def (D : ℕᵒᵖ ⥤ FintypeCat.{u}) :
    lightProfiniteOfSequentialFintypeDiagram D =
      Limits.limit (D ⋙ FintypeCat.toLightProfinite.{u}) := by
  rfl

/-- Any sequential limit of finite discrete spaces is metrizable. -/
theorem metrizableSpace_lightProfiniteOfSequentialFintypeDiagram (D : ℕᵒᵖ ⥤ FintypeCat.{u}) :
    MetrizableSpace (lightProfiniteOfSequentialFintypeDiagram D) :=
  lightProfinite_metrizableSpace _

/-- Every `S : LightProfinite.{u}` is isomorphic to the sequential limit of `S.fintypeDiagram`. -/
noncomputable def lightProfiniteIsoSequentialLimit (S : LightProfinite.{u}) :
    S ≅ lightProfiniteOfSequentialFintypeDiagram S.fintypeDiagram :=
  S.asLimit.conePointUniqueUpToIso (Limits.limit.isLimit _)

/-- Characterization of light profinite spaces as metrizable sequential inverse limits of finite
discrete spaces with surjective projections and transition maps. -/
theorem lightProfinite_sequentialInverseLimit_metrizable (S : LightProfinite.{u}) :
    MetrizableSpace S ∧
      Nonempty (Limits.IsLimit S.asLimitCone) ∧
      (∀ n : ℕ, Finite (S.component n) ∧ DiscreteTopology (S.component n)) ∧
      (∀ n : ℕ, Function.Surjective (S.proj n)) ∧
      (∀ n : ℕ, Function.Surjective (S.transitionMap n)) := by
  refine ⟨lightProfinite_metrizableSpace S, ⟨S.asLimit⟩, fun n ↦ ?_, S.proj_surjective,
    S.surjective_transitionMap⟩
  have hfin : Finite (S.component n) :=
    inferInstanceAs (Finite (FintypeCat.toLightProfinite.obj (S.fintypeDiagram.obj ⟨n⟩)))
  refine ⟨hfin, discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_⟩
  rw [← isClosed_compl_iff]
  exact (Set.toFinite ({x} : Set (S.component n))ᶜ).isClosed

/-- Equivalence of categories between `LightProfinite.{u}` and `LightDiagram.{u}`. -/
noncomputable def lightProfiniteEquivLightDiagram : LightProfinite.{u} ≌ LightDiagram.{u} :=
  LightProfinite.equivDiagram

theorem lightProfiniteEquivLightDiagram_def :
    (lightProfiniteEquivLightDiagram.{u}) = LightProfinite.equivDiagram := by
  rfl

/-- The transition maps `S.transitionMapLE` in the canonical inverse system of `S` are
surjective. -/
theorem lightProfinite_transitionMapLE_surjective (S : LightProfinite.{u}) {n m : ℕ}
    (h : n ≤ m) : Function.Surjective (S.transitionMapLE h) :=
  S.surjective_transitionMapLE h

/-- Compatibility of canonical projections and transition maps in `S.asLimitCone`. -/
theorem lightProfinite_proj_comp_transitionMap (S : LightProfinite.{u}) (n : ℕ) :
    S.proj (n + 1) ≫ S.transitionMap n = S.proj n :=
  S.proj_comp_transitionMap n

/-- Compatibility of canonical projections and general transition maps `S.transitionMapLE h`. -/
theorem lightProfinite_proj_comp_transitionMapLE (S : LightProfinite.{u}) {n m : ℕ}
    (h : n ≤ m) : S.proj m ≫ S.transitionMapLE h = S.proj n :=
  S.proj_comp_transitionMapLE h

end SequentialLimitsAndMetrizability

section FullFaithfulnessCompactMetrizable

local instance instCompactSpaceULift {α : Type*} [TopologicalSpace α] [CompactSpace α] :
    CompactSpace (ULift.{u} α) :=
  (Homeomorph.ulift : ULift.{u} α ≃ₜ α).symm.compactSpace

local instance instT2SpaceULift {α : Type*} [TopologicalSpace α] [T2Space α] :
    T2Space (ULift.{u} α) :=
  (Homeomorph.ulift : ULift.{u} α ≃ₜ α).symm.t2Space

local instance instTotallyDisconnectedULift {α : Type*} [TopologicalSpace α]
    [TotallyDisconnectedSpace α] : TotallyDisconnectedSpace (ULift.{u} α) :=
  (Homeomorph.ulift : ULift.{u} α ≃ₜ α).symm.totallyDisconnectedSpace

local instance instSecondCountableULift {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] : SecondCountableTopology (ULift.{u} α) :=
  (Homeomorph.ulift : ULift.{u} α ≃ₜ α).isEmbedding.secondCountableTopology

/-- Universe-lifted one-point compactification of `ℕ` in `LightProfinite.{u}`. -/
abbrev onePointNatULift : LightProfinite.{u} :=
  LightProfinite.of (ULift.{u} (OnePoint ℕ))

/-- Canonical homeomorphism between `onePointNatULift.{u}` and `OnePoint ℕ`. -/
def onePointNatULiftHomeo : onePointNatULift.{u} ≃ₜ OnePoint ℕ :=
  Homeomorph.ulift

@[simp]
theorem onePointNatULiftHomeo_apply (x : onePointNatULift.{u}) :
    onePointNatULiftHomeo x = x.down := by
  rfl

@[simp]
theorem onePointNatULiftHomeo_symm_apply (x : OnePoint ℕ) :
    onePointNatULiftHomeo.symm x = ULift.up x := by
  rfl

/-- For any `u`-small sequential space `X`, the counit
`lightCondSetToTopCat.obj X.toLightCondSet ⟶ X` is a homeomorphism. -/
noncomputable def sequentialAdjunctionHomeoULift (X : TopCat.{u}) [SequentialSpace X] :
    lightCondSetToTopCat.obj X.toLightCondSet ≃ₜ X where
  toFun := LightCondSet.topCatAdjunction.counit.app X
  invFun x := (ContinuousMap.const (LightProfinite.of PUnit.{u + 1}) x :
    C(LightProfinite.of PUnit.{u + 1}, X))
  left_inv x := by
    apply ContinuousMap.ext
    rintro ⟨⟩
    rfl
  right_inv x := rfl
  continuous_toFun := (LightCondSet.topCatAdjunction.counit.app X).hom.continuous
  continuous_invFun := by
    apply SeqContinuous.continuous
    intro f p h
    let g : C(onePointNatULift.{u}, X) :=
      (OnePoint.continuousMapMkNat f p h).comp
        (onePointNatULiftHomeo : C(onePointNatULift.{u}, OnePoint ℕ))
    let uApp : C(onePointNatULift.{u}, lightCondSetToTopCat.obj X.toLightCondSet) :=
      ((LightCondSet.topCatAdjunction.unit.app X.toLightCondSet).hom.app ⟨onePointNatULift.{u}⟩) g
    have hu : Continuous (fun t : OnePoint ℕ ↦ uApp (onePointNatULiftHomeo.symm t)) :=
      uApp.continuous.comp onePointNatULiftHomeo.symm.continuous
    rw [OnePoint.continuous_iff_from_nat] at hu
    exact hu

/-- The counit of `LightCondSet.sequentialAdjunction.{u}` is an isomorphism at every object
`X : Sequential.{u}`. -/
noncomputable def sequentialAdjunctionCounitIsoULift (X : Sequential.{u}) :
    LightCondSet.lightCondSetToSequential.obj
      (LightCondSet.sequentialToLightCondSet.obj X) ≅ X :=
  Sequential.isoOfHomeo (sequentialAdjunctionHomeoULift X.toTop)

private lemma isIso_sequentialAdjunction_counit_app_uLift (X : Sequential.{u}) :
    IsIso (LightCondSet.sequentialAdjunction.{u}.counit.app X) := by
  have h : LightCondSet.sequentialAdjunction.{u}.counit.app X =
      (sequentialAdjunctionCounitIsoULift X).hom := by
    apply InducedCategory.hom_ext
    apply TopCat.hom_ext
    ext x
    rfl
  rw [h]
  infer_instance

/-- Universe-polymorphic full faithfulness of `sequentialToLightCondSet.{u}` on all `u`-small
sequential spaces. -/
noncomputable def fullyFaithfulSequentialToLightCondSetULift :
    LightCondSet.sequentialToLightCondSet.{u}.FullyFaithful := by
  have : IsIso LightCondSet.sequentialAdjunction.{u}.counit := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    exact isIso_sequentialAdjunction_counit_app_uLift X
  exact LightCondSet.sequentialAdjunction.{u}.fullyFaithfulROfIsIsoCounit

/-- The object property on `TopCat.{u}` selecting compact metrizable spaces. -/
def compactMetrizableTopCatProperty : ObjectProperty TopCat.{u} :=
  fun X ↦ CompactSpace X ∧ MetrizableSpace X

@[simp]
theorem compactMetrizableTopCatProperty_iff (X : TopCat.{u}) :
    compactMetrizableTopCatProperty X ↔ CompactSpace X ∧ MetrizableSpace X :=
  Iff.rfl

/-- Restriction of `topCatToLightCondSet.{u}` to the full subcategory of compact metrizable
spaces. -/
noncomputable def compactMetrizableToLightCondSet :
    compactMetrizableTopCatProperty.{u}.FullSubcategory ⥤ LightCondSet.{u} :=
  compactMetrizableTopCatProperty.ι ⋙ topCatToLightCondSet.{u}

theorem compactMetrizableToLightCondSet_def :
    (compactMetrizableToLightCondSet.{u}) =
      compactMetrizableTopCatProperty.ι ⋙ topCatToLightCondSet.{u} := by
  rfl

private def compactMetrizableToSequential :
    compactMetrizableTopCatProperty.{u}.FullSubcategory ⥤ Sequential.{u} where
  obj X :=
    let _ : CompactSpace X.obj := X.property.1
    let _ : MetrizableSpace X.obj := X.property.2
    Sequential.of X.obj
  map f := InducedCategory.homMk f.hom

private def compactMetrizableToSequentialFullyFaithful :
    compactMetrizableToSequential.{u}.FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

private noncomputable def compactMetrizableToLightCondSetIso :
    compactMetrizableToLightCondSet.{u} ≅
      compactMetrizableToSequential.{u} ⋙ LightCondSet.sequentialToLightCondSet.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp [compactMetrizableToLightCondSet, LightCondSet.sequentialToLightCondSet]; rfl)

/-- `topCatToLightCondSet.{u}` restricted to compact metrizable spaces is fully faithful. -/
noncomputable def compactMetrizableToLightCondSetFullyFaithful :
    compactMetrizableToLightCondSet.{u}.FullyFaithful :=
  (compactMetrizableToSequentialFullyFaithful.comp
    fullyFaithfulSequentialToLightCondSetULift).ofIso compactMetrizableToLightCondSetIso.symm

/-- Canonical Yoneda bijection between continuous maps `C(X, Y)` and morphisms in
`LightCondSet.{u}` for any `u`-small metrizable `X` and topological `Y`. -/
noncomputable def metrizableYonedaHomEquivULift (X Y : Type u) [TopologicalSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] :
    C(X, Y) ≃
      (topCatToLightCondSet.obj (TopCat.of X) ⟶ topCatToLightCondSet.obj (TopCat.of Y)) where
  toFun f := topCatToLightCondSet.map (TopCat.ofHom f)
  invFun φ :=
    let hX : lightCondSetToTopCat.obj (TopCat.of X).toLightCondSet ≃ₜ TopCat.of X :=
      sequentialAdjunctionHomeoULift (TopCat.of X)
    let isoX : lightCondSetToTopCat.obj (TopCat.of X).toLightCondSet ≅ TopCat.of X :=
      TopCat.isoOfHomeo hX
    (isoX.inv ≫ (LightCondSet.topCatAdjunction.homEquiv (TopCat.of X).toLightCondSet
      (TopCat.of Y)).symm φ).hom
  left_inv f := by
    ext x
    rfl
  right_inv φ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext S
    apply ConcreteCategory.hom_ext
    intro f
    apply ContinuousMap.ext
    intro s
    let pt : LightProfinite.of PUnit.{u + 1} ⟶ S.unop :=
      CompHausLike.ofHom _ (ContinuousMap.const (LightProfinite.of PUnit.{u + 1}) s)
    have hnat := NatTrans.naturality_apply φ.hom pt.op f
    have hval := congrArg (fun (g : (topCatToLightCondSet.obj (TopCat.of Y)).obj.obj
        ⟨LightProfinite.of PUnit.{u + 1}⟩) ↦ (show C(LightProfinite.of PUnit.{u + 1}, Y) from g)
        PUnit.unit) hnat
    let fC : C(S.unop, X) := f
    change (show C(LightProfinite.of PUnit.{u + 1}, Y) from
      φ.hom.app ⟨LightProfinite.of PUnit.{u + 1}⟩ (ContinuousMap.const _ (fC s))) PUnit.unit =
      (show C(S.unop, Y) from φ.hom.app S f) s
    exact hval

/-- For any `u`-small metrizable space `X` and any `u`-small topological space `Y`,
`topCatToLightCondSet` induces a bijection `C(X, Y) ≃ (X.toLightCondSet ⟶ Y.toLightCondSet)`. -/
theorem topCatToLightCondSet_map_bijective_of_metrizable (X Y : Type u) [TopologicalSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] :
    Function.Bijective (fun f : C(X, Y) ↦ topCatToLightCondSet.map (TopCat.ofHom f)) :=
  (metrizableYonedaHomEquivULift X Y).bijective

@[simp]
theorem metrizableYonedaHomEquivULift_apply (X Y : Type u) [TopologicalSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    metrizableYonedaHomEquivULift X Y f = topCatToLightCondSet.map (TopCat.ofHom f) := by
  rfl

theorem metrizableYonedaHomEquivULift_id (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    metrizableYonedaHomEquivULift X X (ContinuousMap.id X) =
      𝟙 (topCatToLightCondSet.obj (TopCat.of X)) := by
  simp [metrizableYonedaHomEquivULift]

theorem metrizableYonedaHomEquivULift_comp {X Y Z : Type u} [TopologicalSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    metrizableYonedaHomEquivULift X Z (g.comp f) =
      metrizableYonedaHomEquivULift X Y f ≫ metrizableYonedaHomEquivULift Y Z g := by
  simp [metrizableYonedaHomEquivULift, TopCat.ofHom_comp]

@[simp]
theorem metrizableYonedaHomEquivULift_symm_id (X : Type u) [TopologicalSpace X]
    [MetrizableSpace X] :
    (metrizableYonedaHomEquivULift X X).symm (𝟙 (topCatToLightCondSet.obj (TopCat.of X))) =
      ContinuousMap.id X := by
  apply (metrizableYonedaHomEquivULift X X).injective
  simp

@[simp]
theorem metrizableYonedaHomEquivULift_symm_comp {X Y Z : Type u} [TopologicalSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] [TopologicalSpace Z]
    (φ : topCatToLightCondSet.obj (TopCat.of X) ⟶ topCatToLightCondSet.obj (TopCat.of Y))
    (ψ : topCatToLightCondSet.obj (TopCat.of Y) ⟶ topCatToLightCondSet.obj (TopCat.of Z)) :
    (metrizableYonedaHomEquivULift X Z).symm (φ ≫ ψ) =
      ((metrizableYonedaHomEquivULift Y Z).symm ψ).comp
        ((metrizableYonedaHomEquivULift X Y).symm φ) := by
  apply (metrizableYonedaHomEquivULift X Z).injective
  rw [Equiv.apply_symm_apply, metrizableYonedaHomEquivULift_comp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp]
theorem metrizableYonedaHomEquivULift_symm_apply_punit {X Y : Type u} [TopologicalSpace X]
    [MetrizableSpace X] [TopologicalSpace Y]
    (φ : topCatToLightCondSet.obj (TopCat.of X) ⟶ topCatToLightCondSet.obj (TopCat.of Y))
    (x : X) :
    (metrizableYonedaHomEquivULift X Y).symm φ x =
      (show C(LightProfinite.of PUnit.{u + 1}, Y) from
        φ.hom.app ⟨LightProfinite.of PUnit.{u + 1}⟩ (ContinuousMap.const _ x)) PUnit.unit := by
  rfl

/-- Isomorphism reflection for metrizable (in particular compact metrizable) spaces under
`topCatToLightCondSet.{u}`: condensed isomorphisms correspond bijectively to homeomorphisms. -/
noncomputable def compactMetrizableLightCondSetIsoEquivHomeo (X Y : Type u) [TopologicalSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] :
    (topCatToLightCondSet.obj (TopCat.of X) ≅ topCatToLightCondSet.obj (TopCat.of Y)) ≃
      (X ≃ₜ Y) where
  toFun e :=
    { toFun := (metrizableYonedaHomEquivULift X Y).symm e.hom
      invFun := (metrizableYonedaHomEquivULift Y X).symm e.inv
      left_inv := fun x ↦ by
        have hcomp :
            ((metrizableYonedaHomEquivULift Y X).symm e.inv).comp
              ((metrizableYonedaHomEquivULift X Y).symm e.hom) = ContinuousMap.id X := by
          rw [← metrizableYonedaHomEquivULift_symm_comp, e.hom_inv_id,
            metrizableYonedaHomEquivULift_symm_id]
        exact congrArg (fun m : C(X, X) ↦ m x) hcomp
      right_inv := fun y ↦ by
        have hcomp :
            ((metrizableYonedaHomEquivULift X Y).symm e.hom).comp
              ((metrizableYonedaHomEquivULift Y X).symm e.inv) = ContinuousMap.id Y := by
          rw [← metrizableYonedaHomEquivULift_symm_comp, e.inv_hom_id,
            metrizableYonedaHomEquivULift_symm_id]
        exact congrArg (fun m : C(Y, Y) ↦ m y) hcomp
      continuous_toFun := ((metrizableYonedaHomEquivULift X Y).symm e.hom).continuous
      continuous_invFun := ((metrizableYonedaHomEquivULift Y X).symm e.inv).continuous }
  invFun h :=
    { hom := metrizableYonedaHomEquivULift X Y (h : C(X, Y))
      inv := metrizableYonedaHomEquivULift Y X (h.symm : C(Y, X))
      hom_inv_id := by
        rw [← metrizableYonedaHomEquivULift_comp]
        have hc : (h.symm : C(Y, X)).comp (h : C(X, Y)) = ContinuousMap.id X := by
          ext x; simp
        rw [hc, metrizableYonedaHomEquivULift_id]
      inv_hom_id := by
        rw [← metrizableYonedaHomEquivULift_comp]
        have hc : (h : C(X, Y)).comp (h.symm : C(Y, X)) = ContinuousMap.id Y := by
          ext y; simp
        rw [hc, metrizableYonedaHomEquivULift_id] }
  left_inv e := by
    apply Iso.ext
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext S
    apply ConcreteCategory.hom_ext
    intro g
    change ((topCatToLightCondSet.map (TopCat.ofHom
      ((metrizableYonedaHomEquivULift X Y).symm e.hom))).hom.app S) g = (e.hom.hom.app S) g
    rw [← metrizableYonedaHomEquivULift_apply, Equiv.apply_symm_apply]
  right_inv h := by
    ext x
    change ((metrizableYonedaHomEquivULift X Y).symm
      (metrizableYonedaHomEquivULift X Y (h : C(X, Y)))) x = h x
    rw [Equiv.symm_apply_apply]
    rfl

/-- Isomorphism reflection on `compactMetrizableTopCatProperty.{u}.FullSubcategory`. -/
theorem compactMetrizableToLightCondSet_iso_iff
    (X Y : compactMetrizableTopCatProperty.{u}.FullSubcategory) :
    Nonempty (compactMetrizableToLightCondSet.obj X ≅ compactMetrizableToLightCondSet.obj Y) ↔
      Nonempty (X.obj ≃ₜ Y.obj) := by
  have : MetrizableSpace X.obj := X.property.2
  have : MetrizableSpace Y.obj := Y.property.2
  change Nonempty (topCatToLightCondSet.obj (TopCat.of X.obj) ≅
      topCatToLightCondSet.obj (TopCat.of Y.obj)) ↔ Nonempty (X.obj ≃ₜ Y.obj)
  exact ⟨fun ⟨e⟩ ↦ ⟨compactMetrizableLightCondSetIsoEquivHomeo X.obj Y.obj e⟩,
    fun ⟨h⟩ ↦ ⟨(compactMetrizableLightCondSetIsoEquivHomeo X.obj Y.obj).symm h⟩⟩

/-- Two compact metrizable spaces are homeomorphic if and only if their associated light condensed
sets are isomorphic. -/
theorem compactMetrizable_lightCondSet_iso_iff_nonempty_homeo (X Y : Type u) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MetrizableSpace Y] :
    Nonempty (topCatToLightCondSet.obj (TopCat.of X) ≅ topCatToLightCondSet.obj (TopCat.of Y)) ↔
      Nonempty (X ≃ₜ Y) := by
  let X' : compactMetrizableTopCatProperty.{u}.FullSubcategory :=
    ⟨TopCat.of X, ‹CompactSpace X›, ‹MetrizableSpace X›⟩
  let Y' : compactMetrizableTopCatProperty.{u}.FullSubcategory :=
    ⟨TopCat.of Y, ‹CompactSpace Y›, ‹MetrizableSpace Y›⟩
  change Nonempty (compactMetrizableToLightCondSet.obj X' ≅
      compactMetrizableToLightCondSet.obj Y') ↔ Nonempty (X'.obj ≃ₜ Y'.obj)
  exact compactMetrizableToLightCondSet_iso_iff X' Y'

/-- A continuous map between compact (domain) and metrizable (domain & codomain) spaces becomes
an isomorphism in `LightCondSet.{u}` if and only if it is bijective. -/
theorem isIso_topCatToLightCondSet_map_iff_bijective (X Y : Type u) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] (f : C(X, Y)) :
    IsIso (topCatToLightCondSet.map (TopCat.ofHom f)) ↔ Function.Bijective f := by
  constructor
  · intro h
    let e : topCatToLightCondSet.obj (TopCat.of X) ≅ topCatToLightCondSet.obj (TopCat.of Y) :=
      asIso (topCatToLightCondSet.map (TopCat.ofHom f))
    let h' := compactMetrizableLightCondSetIsoEquivHomeo X Y e
    have hfun : (h' : X → Y) = f := by
      ext x
      change (metrizableYonedaHomEquivULift X Y).symm
        (topCatToLightCondSet.map (TopCat.ofHom f)) x = f x
      rw [← metrizableYonedaHomEquivULift_apply, Equiv.symm_apply_apply]
    rw [← hfun]
    exact h'.bijective
  · intro hbij
    let h' : X ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
      (by simpa [Equiv.ofBijective] using f.continuous)
    have hf : f = (h' : C(X, Y)) := by
      ext x
      rfl
    rw [hf]
    exact inferInstanceAs (IsIso ((compactMetrizableLightCondSetIsoEquivHomeo X Y).symm h').hom)

/-- Full faithfulness of `lightProfiniteToLightCondSet.{u}` on `LightProfinite.{u}`. -/
noncomputable def lightProfiniteToCondensedHomEquiv (S T : LightProfinite.{u}) :
    (S ⟶ T) ≃ (S.toCondensed ⟶ T.toCondensed) :=
  lightProfiniteToLightCondSetFullyFaithful.homEquiv

@[simp]
theorem lightProfiniteToCondensedHomEquiv_apply (S T : LightProfinite.{u}) (f : S ⟶ T) :
    lightProfiniteToCondensedHomEquiv S T f = lightProfiniteToLightCondSet.map f := by
  rfl

theorem lightProfiniteToCondensedHomEquiv_id (S : LightProfinite.{u}) :
    lightProfiniteToCondensedHomEquiv S S (𝟙 S) = 𝟙 S.toCondensed := by
  simp

theorem lightProfiniteToCondensedHomEquiv_comp {S T U : LightProfinite.{u}} (f : S ⟶ T)
    (g : T ⟶ U) :
    lightProfiniteToCondensedHomEquiv S U (f ≫ g) =
      lightProfiniteToCondensedHomEquiv S T f ≫ lightProfiniteToCondensedHomEquiv T U g := by
  simp

/-- Isomorphism reflection for `LightProfinite.{u}` under `lightProfiniteToLightCondSet`. -/
noncomputable def lightProfiniteToCondensedIsoEquivHomeo (S T : LightProfinite.{u}) :
    (S.toCondensed ≅ T.toCondensed) ≃ (S ≃ₜ T) where
  toFun e :=
    let i := lightProfiniteToLightCondSetFullyFaithful.preimageIso e
    TopCat.homeoOfIso (LightProfinite.toTopCat.mapIso i)
  invFun h :=
    lightProfiniteToLightCondSet.mapIso
      (CompHausLike.isoOfHomeo h : S ≅ T)
  left_inv e := by
    apply Iso.ext
    change lightProfiniteToLightCondSet.map
      ((CompHausLike.isoOfHomeo (TopCat.homeoOfIso
        (LightProfinite.toTopCat.mapIso
          (lightProfiniteToLightCondSetFullyFaithful.preimageIso e))) : S ≅ T).hom) = e.hom
    have him : (CompHausLike.isoOfHomeo (TopCat.homeoOfIso
        (LightProfinite.toTopCat.mapIso
          (lightProfiniteToLightCondSetFullyFaithful.preimageIso e))) : S ≅ T).hom =
        (lightProfiniteToLightCondSetFullyFaithful.preimageIso e).hom := by
      ext x; rfl
    rw [him]
    exact lightProfiniteToLightCondSetFullyFaithful.map_preimage e.hom
  right_inv h := by
    ext x
    change ((lightProfiniteToLightCondSetFullyFaithful.preimageIso
      (lightProfiniteToLightCondSet.mapIso (CompHausLike.isoOfHomeo h : S ≅ T))).hom) x = h x
    have hpre : (lightProfiniteToLightCondSetFullyFaithful.preimageIso
        (lightProfiniteToLightCondSet.mapIso (CompHausLike.isoOfHomeo h : S ≅ T))).hom =
        (CompHausLike.isoOfHomeo h : S ≅ T).hom :=
      lightProfiniteToLightCondSetFullyFaithful.preimage_map _
    rw [hpre]
    rfl

theorem lightProfinite_toCondensed_iso_iff_nonempty_homeo (S T : LightProfinite.{u}) :
    Nonempty (S.toCondensed ≅ T.toCondensed) ↔ Nonempty (S ≃ₜ T) :=
  ⟨fun ⟨e⟩ ↦ ⟨lightProfiniteToCondensedIsoEquivHomeo S T e⟩,
    fun ⟨h⟩ ↦ ⟨(lightProfiniteToCondensedIsoEquivHomeo S T).symm h⟩⟩

end FullFaithfulnessCompactMetrizable

/-! ## Section 2: Cantor Presentations of Light Profinite & Compact Metrizable Spaces -/

section CantorPresentations

/-- The Cantor space `ℕ → Bool` viewed as an object of `LightProfinite.{0}`. -/
abbrev cantorLightProfinite : LightProfinite.{0} :=
  LightProfinite.of (ℕ → Bool)

local instance instCompactSpaceULiftCantor : CompactSpace (ULift.{u} (ℕ → Bool)) :=
  (Homeomorph.ulift : ULift.{u} (ℕ → Bool) ≃ₜ (ℕ → Bool)).symm.compactSpace

local instance instT2SpaceULiftCantor : T2Space (ULift.{u} (ℕ → Bool)) :=
  (Homeomorph.ulift : ULift.{u} (ℕ → Bool) ≃ₜ (ℕ → Bool)).symm.t2Space

local instance instTotallyDisconnectedULiftCantor :
    TotallyDisconnectedSpace (ULift.{u} (ℕ → Bool)) :=
  (Homeomorph.ulift : ULift.{u} (ℕ → Bool) ≃ₜ (ℕ → Bool)).symm.totallyDisconnectedSpace

local instance instSecondCountableULiftCantor :
    SecondCountableTopology (ULift.{u} (ℕ → Bool)) :=
  (Homeomorph.ulift : ULift.{u} (ℕ → Bool) ≃ₜ (ℕ → Bool)).isEmbedding.secondCountableTopology

/-- Universe-lifted Cantor space `ULift.{u} (ℕ → Bool)` in `LightProfinite.{u}`. -/
abbrev cantorLightProfiniteULift : LightProfinite.{u} :=
  LightProfinite.of (ULift.{u} (ℕ → Bool))

/-- Canonical homeomorphism `cantorLightProfiniteULift.{u} ≃ₜ (ℕ → Bool)`. -/
def cantorLightProfiniteULiftHomeo : cantorLightProfiniteULift.{u} ≃ₜ (ℕ → Bool) :=
  Homeomorph.ulift

@[simp]
theorem cantorLightProfiniteULiftHomeo_apply (x : cantorLightProfiniteULift.{u}) :
    cantorLightProfiniteULiftHomeo x = x.down := by
  rfl

@[simp]
theorem cantorLightProfiniteULiftHomeo_symm_apply (x : ℕ → Bool) :
    cantorLightProfiniteULiftHomeo.symm x = ULift.up x := by
  rfl

/-- Every nonempty light profinite space receives a continuous surjection and quotient map from
Cantor space `ℕ → Bool`. -/
theorem cantorSpace_quotientMap_lightProfinite (S : LightProfinite.{u}) [Nonempty S] :
    ∃ q : C(ℕ → Bool, S), Function.Surjective q ∧ Topology.IsQuotientMap q := by
  rcases PaperLib.Condensed.StoneanLightKakutani.cantorSpace_surjects_lightProfinite S with hE | hq
  · exact absurd ‹Nonempty S› (not_nonempty_iff.mpr hE)
  · exact hq

/-- Every nonempty compact metrizable space receives a continuous surjection and quotient map from
Cantor space `ℕ → Bool`. -/
theorem cantorSpace_quotientMap_compactMetrizable (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [MetrizableSpace K] [Nonempty K] :
    ∃ q : C(ℕ → Bool, K), Function.Surjective q ∧ Topology.IsQuotientMap q :=
  PaperLib.Condensed.StoneanLightKakutani.cantorSpace_surjects_compactMetrizable K

/-- Every nonempty light profinite space is homeomorphic to a topological quotient of `ℕ → Bool`. -/
theorem cantorSpace_exists_homeomorph_quotient_lightProfinite (S : LightProfinite.{u})
    [Nonempty S] :
    ∃ (r : Setoid (ℕ → Bool)), Nonempty (Quotient r ≃ₜ S) := by
  obtain ⟨q, _, hq⟩ := cantorSpace_quotientMap_lightProfinite S
  exact ⟨Setoid.ker q, ⟨hq.homeomorph⟩⟩

/-- Every nonempty compact metrizable space is homeomorphic to a topological quotient of
`ℕ → Bool`. -/
theorem cantorSpace_exists_homeomorph_quotient_compactMetrizable (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [MetrizableSpace K] [Nonempty K] :
    ∃ (r : Setoid (ℕ → Bool)), Nonempty (Quotient r ≃ₜ K) := by
  obtain ⟨q, _, hq⟩ := cantorSpace_quotientMap_compactMetrizable K
  exact ⟨Setoid.ker q, ⟨hq.homeomorph⟩⟩

/-- Every nonempty `S : LightProfinite.{0}` receives a continuous surjection from
`cantorLightProfinite` that is simultaneously an epimorphism, an effective epimorphism, and a
topological quotient map. -/
theorem cantorLightProfinite_exists_epi (S : LightProfinite.{0}) [Nonempty S] :
    ∃ π : cantorLightProfinite ⟶ S,
      Epi π ∧ EffectiveEpi π ∧ Function.Surjective π ∧ Topology.IsQuotientMap π := by
  obtain ⟨q, hsurj, hquot⟩ := cantorSpace_quotientMap_lightProfinite S
  let π : cantorLightProfinite ⟶ S := CompHausLike.ofHom _ q
  have hsurj' : Function.Surjective π := hsurj
  have hepi : Epi π := (LightProfinite.epi_iff_surjective π).mpr hsurj'
  have heff : EffectiveEpi π := (LightProfinite.effectiveEpi_iff_surjective π).mpr hsurj'
  exact ⟨π, hepi, heff, hsurj', hquot⟩

/-- Every nonempty `S : LightProfinite.{0}` receives a regular epimorphism from
`cantorLightProfinite` in `LightProfinite.{0}`. -/
theorem cantorLightProfinite_exists_regularEpi (S : LightProfinite.{0}) [Nonempty S] :
    ∃ π : cantorLightProfinite ⟶ S, Nonempty (RegularEpi π) ∧ Function.Surjective π := by
  obtain ⟨π, _, heff, hsurj, _⟩ := cantorLightProfinite_exists_epi S
  let _ : EffectiveEpi π := heff
  exact ⟨π, ⟨regularEpiOfEffectiveEpi π⟩, hsurj⟩

/-- In `LightCondSet.{0}`, `S.toCondensed` receives an epimorphism (and regular/effective
epimorphism) from `cantorLightProfinite.toCondensed` for every nonempty `S : LightProfinite.{0}`. -/
theorem cantorLightProfinite_condensed_exists_epi (S : LightProfinite.{0}) [Nonempty S] :
    ∃ π : cantorLightProfinite ⟶ S,
      Epi (lightProfiniteToLightCondSet.map π) ∧
      EffectiveEpi (lightProfiniteToLightCondSet.map π) ∧
      Nonempty (RegularEpi (lightProfiniteToLightCondSet.map π)) := by
  obtain ⟨π, hepi, _, _, _⟩ := cantorLightProfinite_exists_epi S
  let _ : Epi π := hepi
  have hepiC : Epi (lightProfiniteToLightCondSet.map π) := inferInstance
  let regC : RegularEpi (lightProfiniteToLightCondSet.map π) := regularEpiOfEpi _
  have heffC : EffectiveEpi (lightProfiniteToLightCondSet.map π) := by
    rw [← isRegularEpi_iff_effectiveEpi]
    exact ⟨⟨regC⟩⟩
  exact ⟨π, hepiC, heffC, ⟨regC⟩⟩

/-- For every nonempty compact metrizable space `K : Type 0`, `(TopCat.of K).toLightCondSet`
receives an epimorphism (hence regular and effective epimorphism) from
`cantorLightProfinite.toCondensed` in `LightCondSet.{0}`. -/
theorem cantorLightProfinite_condensed_exists_epi_compactMetrizable (K : Type 0)
    [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [Nonempty K] :
    ∃ (q : C(ℕ → Bool, K)) (π : cantorLightProfinite.toCondensed ⟶ (TopCat.of K).toLightCondSet),
      Function.Surjective q ∧ Topology.IsQuotientMap q ∧
      Epi π ∧ EffectiveEpi π ∧ Nonempty (RegularEpi π) := by
  obtain ⟨q, hsurj, hquot⟩ := cantorSpace_quotientMap_compactMetrizable K
  let isoC := lightProfiniteToLightCondSetIsoTopCatToLightCondSet.app cantorLightProfinite
  let f : topCatToLightCondSet.obj (TopCat.of (ℕ → Bool)) ⟶
      topCatToLightCondSet.obj (TopCat.of K) :=
    topCatToLightCondSet.map (TopCat.ofHom q)
  have hf_epi : Epi f := by
    rw [LightCondSet.epi_iff_locallySurjective_on_lightProfinite]
    intro S y
    let yC : C(S, K) := y
    let PSet : Set (S × (ℕ → Bool)) := { p | yC p.1 = q p.2 }
    have hPSet_closed : IsClosed PSet :=
      isClosed_eq (yC.continuous.comp continuous_fst) (q.continuous.comp continuous_snd)
    have : CompactSpace PSet := isCompact_iff_compactSpace.mp hPSet_closed.isCompact
    let S' : LightProfinite.{0} := LightProfinite.of PSet
    let φ : S' ⟶ S :=
      CompHausLike.ofHom _ ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩
    have hφ : Function.Surjective φ := by
      intro s
      obtain ⟨b, hb⟩ := hsurj (yC s)
      exact ⟨⟨(s, b), hb.symm⟩, rfl⟩
    let x : topCatToLightCondSet.obj (TopCat.of (ℕ → Bool)) |>.obj.obj ⟨S'⟩ :=
      (⟨fun p : S' ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩ : C(S', ℕ → Bool))
    refine ⟨S', φ, hφ, x, ?_⟩
    change ContinuousMap.comp q x = ContinuousMap.comp yC φ.hom.hom
    ext p
    exact p.2.symm
  let f' : (LightProfinite.toTopCat ⋙ topCatToLightCondSet).obj cantorLightProfinite ⟶
      topCatToLightCondSet.obj (TopCat.of K) := f
  have : Epi f' := hf_epi
  let π : cantorLightProfinite.toCondensed ⟶ (TopCat.of K).toLightCondSet := isoC.hom ≫ f'
  have hπ_epi : Epi π := epi_comp isoC.hom f'
  let regπ : RegularEpi π := regularEpiOfEpi π
  have heffπ : EffectiveEpi π := by
    rw [← isRegularEpi_iff_effectiveEpi]
    exact ⟨⟨regπ⟩⟩
  exact ⟨q, π, hsurj, hquot, hπ_epi, heffπ, ⟨regπ⟩⟩

/-- Universe-polymorphic Cantor presentation for any nonempty `S : LightProfinite.{u}`. -/
theorem cantorLightProfiniteULift_exists_epi (S : LightProfinite.{u}) [Nonempty S] :
    ∃ π : cantorLightProfiniteULift.{u} ⟶ S,
      Epi π ∧ EffectiveEpi π ∧ Function.Surjective π ∧
      Epi (lightProfiniteToLightCondSet.map π) := by
  obtain ⟨q, hsurj, _⟩ := cantorSpace_quotientMap_lightProfinite S
  let q' : C(cantorLightProfiniteULift.{u}, S) :=
    q.comp (cantorLightProfiniteULiftHomeo : C(cantorLightProfiniteULift.{u}, ℕ → Bool))
  let π : cantorLightProfiniteULift.{u} ⟶ S := CompHausLike.ofHom _ q'
  have hsurj' : Function.Surjective π := hsurj.comp cantorLightProfiniteULiftHomeo.surjective
  have hepi : Epi π := (LightProfinite.epi_iff_surjective π).mpr hsurj'
  have heff : EffectiveEpi π := (LightProfinite.effectiveEpi_iff_surjective π).mpr hsurj'
  have : Epi π := hepi
  exact ⟨π, hepi, heff, hsurj', inferInstance⟩

end CantorPresentations

/-! ## Section 3: Internal Projectivity of `ℕ ∪ {∞}` and Null-Sequence Splitting -/

section InternalProjectivity

/-- For any commutative ring `R : Type`, the free light condensed `R`-module on `ℕ∪{∞}` is
internally projective. -/
theorem freeNatUnionInfty_internallyProjective (R : Type) [CommRing R] :
    InternallyProjective ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) :=
  LightCondensed.internallyProjective_free_natUnionInfty R

/-- For any commutative ring `R : Type`, the null-sequence summand `nullSequenceFreeModule R` is
internally projective. -/
theorem nullSequenceFreeModule_isInternallyProjective (R : Type) [CommRing R] :
    InternallyProjective (nullSequenceFreeModule R) :=
  PaperLib.Condensed.PyknoticSixFunctors.nullSequenceFreeModule_internallyProjective R

/-- For any internally projective object `P` in `LightCondMod.{u} R`, `(ihom P)` preserves
epimorphisms. -/
theorem internallyProjective_ihom_epi {R : Type u} [CommRing R] (P : LightCondMod.{u} R)
    [InternallyProjective P] {A B : LightCondMod.{u} R} (e : A ⟶ B) [Epi e] :
    Epi ((ihom P).map e) :=
  inferInstance

/-- For any internally projective `P` in `LightCondMod.{u} R`, any morphism
`P ⊗ R[S] ⟶ B` lifts locally along any epimorphism `e : A ⟶ B` after a surjection `S' ⟶ S`. -/
theorem internallyProjective_tensor_lift_against_epi {R : Type u} [CommRing R]
    (P : LightCondMod.{u} R) [InternallyProjective P] {A B : LightCondMod.{u} R}
    (e : A ⟶ B) [Epi e] (S : LightProfinite.{u})
    (g : P ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ B) :
    ∃ (S' : LightProfinite.{u}) (π : S' ⟶ S) (_ : Function.Surjective π)
      (g' : P ⊗ (LightCondensed.free R).obj S'.toCondensed ⟶ A),
      (P ◁ ((lightProfiniteToLightCondSet ⋙ LightCondensed.free R).map π)) ≫ g = g' ≫ e :=
  (LightCondensed.internallyProjective_iff_tensor_condition R P).mp inferInstance e S g

/-- Biproduct splitting `R[ℕ∪{∞}] ≅ R[*] ⊞ nullSequenceFreeModule R` in `LightCondMod R`. -/
noncomputable def freeNatUnionInftyBiprodIso (R : Type) [CommRing R] :
    (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed ≅
      (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed ⊞
        nullSequenceFreeModule R :=
  PaperLib.Condensed.PyknoticSixFunctors.freeNatUnionInftyIsoBiprodNullSequence R

/-- Internal projectivity of `R[ℕ∪{∞}]` and `nullSequenceFreeModule R` in `LightCondMod R`,
together with internal-hom epimorphism preservation and tensor lifting against epimorphisms. -/
theorem convergentSequence_internallyProjective_light (R : Type) [CommRing R] :
    InternallyProjective ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) ∧
      InternallyProjective (nullSequenceFreeModule R) ∧
      (∀ {A B : LightCondMod R} (e : A ⟶ B) [Epi e],
        Epi ((ihom ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed)).map e)) ∧
      (∀ {A B : LightCondMod R} (e : A ⟶ B) [Epi e] (S : LightProfinite.{0})
        (g : (LightCondensed.free R).obj (S ⊗ ℕ∪{∞}).toCondensed ⟶ B),
        ∃ (S' : LightProfinite.{0}) (π : S' ⟶ S) (_ : Function.Surjective π)
          (g' : (LightCondensed.free R).obj (S' ⊗ ℕ∪{∞}).toCondensed ⟶ A),
          (LightCondensed.free R).map (lightProfiniteToLightCondSet.map (π ▷ ℕ∪{∞})) ≫ g =
            g' ≫ e) := by
  have hP : InternallyProjective ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) :=
    freeNatUnionInfty_internallyProjective R
  have hN : InternallyProjective (nullSequenceFreeModule R) :=
    nullSequenceFreeModule_isInternallyProjective R
  refine ⟨hP, hN, fun e _ ↦ internallyProjective_ihom_epi _ e, ?_⟩
  exact (LightCondensed.free_lightProfinite_internallyProjective_iff_tensor_condition' R
    ℕ∪{∞}).mp hP

end InternalProjectivity

section NullSequenceSplitting

/-- A function `OnePoint ℕ → Y` into a discrete space is continuous if and only if it is
eventually constant equal to `f ∞`. -/
theorem continuous_onePointNat_iff_eventually_const {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] (f : OnePoint ℕ → Y) :
    Continuous f ↔ ∃ N : ℕ, ∀ n ≥ N, f n = f ∞ := by
  rw [OnePoint.continuous_iff_from_nat, nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]

/-- A sequence `g : ℕ → R` into a discrete space with zero vanishes at infinity if and only if
its support is finite. -/
theorem zeroAtInfty_nat_iff_finite_support {R : Type*} [Zero R] [TopologicalSpace R]
    [DiscreteTopology R] (g : ℕ → R) :
    Filter.Tendsto g (Filter.cocompact ℕ) (𝓝 0) ↔ (Function.support g).Finite := by
  rw [cocompact_eq_cofinite, nhds_discrete, Filter.tendsto_pure, Filter.eventually_cofinite]
  rfl

/-- Given `c : R` and `g : ℕ →₀ R`, the piecewise function sending `∞ ↦ c` and `n ↦ c + g n` is
continuous on `OnePoint ℕ`. -/
theorem continuous_onePointNat_of_finite_support {R : Type*} [AddCommGroup R]
    [TopologicalSpace R] [DiscreteTopology R] (c : R) (g : ℕ →₀ R) :
    Continuous (OnePoint.rec c (fun n : ℕ ↦ c + g n)) := by
  rw [continuous_onePointNat_iff_eventually_const]
  have hfin : (g.support : Set ℕ).Finite := g.support.finite_toSet
  obtain ⟨N, _, hN⟩ := BddAbove.exists_ge hfin.bddAbove 0
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hnot : n ∉ g.support := fun hmem ↦ by
    have hle : n ≤ N := hN n hmem
    omega
  change c + g n = c
  simp [Finsupp.notMem_support_iff.mp hnot]

local instance instContinuousConstSMulDiscreteRing (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] : ContinuousConstSMul R R :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- Canonical `R`-linear isomorphism `C₀(ℕ, R) ≃ₗ[R] (ℕ →₀ R)` for any discrete ring `R`. -/
noncomputable def zeroAtInftyNatIsoFinsupp (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] :
    C₀(ℕ, R) ≃ₗ[R] (ℕ →₀ R) where
  toFun g :=
    Finsupp.ofSupportFinite g ((zeroAtInfty_nat_iff_finite_support g).mp g.zero_at_infty')
  invFun u :=
    { toFun := u
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := (zeroAtInfty_nat_iff_finite_support u).mpr (by simp) }
  left_inv g := by ext n; rfl
  right_inv u := by ext n; rfl
  map_add' g₁ g₂ := by ext n; rfl
  map_smul' r g := by ext n; rfl

@[simp]
theorem zeroAtInftyNatIsoFinsupp_apply (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (g : C₀(ℕ, R)) (n : ℕ) :
    zeroAtInftyNatIsoFinsupp R g n = g n := by
  rfl

@[simp]
theorem zeroAtInftyNatIsoFinsupp_symm_apply_coe (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (u : ℕ →₀ R) (n : ℕ) :
    (zeroAtInftyNatIsoFinsupp R).symm u n = u n := by
  rfl

@[simp]
theorem zeroAtInftyNatIsoFinsupp_symm_toOnePoint_infty (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (u : ℕ →₀ R) :
    ((zeroAtInftyNatIsoFinsupp R).symm u).toOnePoint ∞ = 0 := by
  rfl

theorem zeroAtInftyNatIsoFinsupp_symm_toOnePoint_coe (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (u : ℕ →₀ R) (n : ℕ) :
    ((zeroAtInftyNatIsoFinsupp R).symm u).toOnePoint n = u n := by
  rfl

/-- Explicit `R`-linear splitting `C(OnePoint ℕ, R) ≃ₗ[R] R × (ℕ →₀ R)` sending `f` to
`(f ∞, fun n ↦ f n - f ∞)`. -/
noncomputable def continuousOnePointNatSplit (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] :
    C(OnePoint ℕ, R) ≃ₗ[R] R × (ℕ →₀ R) where
  toFun f := (f ∞, zeroAtInftyNatIsoFinsupp R f.toZeroAtInfty)
  invFun p :=
    ContinuousMap.const (OnePoint ℕ) p.1 + ((zeroAtInftyNatIsoFinsupp R).symm p.2).toOnePoint
  left_inv f := by
    ext x
    induction x using OnePoint.rec
    · simp
    · simp
  right_inv p := by
    ext
    · simp
    · simp
  map_add' f₁ f₂ := by
    ext
    · simp
    · simp
  map_smul' r f := by
    ext
    · simp
    · simp

@[simp]
theorem continuousOnePointNatSplit_apply_fst (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (f : C(OnePoint ℕ, R)) :
    (continuousOnePointNatSplit R f).1 = f ∞ := by
  rfl

@[simp]
theorem continuousOnePointNatSplit_apply_snd (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (f : C(OnePoint ℕ, R)) (n : ℕ) :
    (continuousOnePointNatSplit R f).2 n = f n - f ∞ := by
  rfl

@[simp]
theorem continuousOnePointNatSplit_symm_apply_infty (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (p : R × (ℕ →₀ R)) :
    ((continuousOnePointNatSplit R).symm p) ∞ = p.1 := by
  simp [continuousOnePointNatSplit]

@[simp]
theorem continuousOnePointNatSplit_symm_apply_coe (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (p : R × (ℕ →₀ R)) (n : ℕ) :
    ((continuousOnePointNatSplit R).symm p) n = p.1 + p.2 n := by
  simp [continuousOnePointNatSplit]

theorem continuousOnePointNatSplit_symm_eq_rec (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (p : R × (ℕ →₀ R)) (x : OnePoint ℕ) :
    ((continuousOnePointNatSplit R).symm p) x = OnePoint.rec p.1 (fun n : ℕ ↦ p.1 + p.2 n) x := by
  induction x using OnePoint.rec
  · simp; rfl
  · simp; rfl

/-- `R`-linear shift equivalence `(R × (ℕ →₀ R)) ≃ₗ[R] (ℕ →₀ R)` placing the constant factor at
index `0` and shifting null-sequence coordinates by `n ↦ n + 1`. -/
noncomputable def prodFinsuppNatEquivFinsupp (R : Type*) [Ring R] :
    (R × (ℕ →₀ R)) ≃ₗ[R] (ℕ →₀ R) where
  toFun p := Finsupp.single 0 p.1 + p.2.mapDomain Nat.succ
  invFun h := (h 0, h.comapDomain Nat.succ Nat.succ_injective.injOn)
  left_inv p := by
    have hn : 0 ∉ Set.range Nat.succ := by simp
    ext n
    · simp [Finsupp.mapDomain_of_notMem_range p.2 0 hn]
    · simp [Finsupp.mapDomain_apply_of_injective Nat.succ_injective p.2 n]
  right_inv h := by
    ext n
    cases n with
    | zero =>
      have hn : 0 ∉ Set.range Nat.succ := by simp
      simp [Finsupp.mapDomain_of_notMem_range _ 0 hn]
    | succ k =>
      simp [Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
  map_add' p₁ p₂ := by
    simp [Finsupp.single_add, Finsupp.mapDomain_add]
    abel
  map_smul' r p := by
    simp [Finsupp.smul_single, Finsupp.mapDomain_smul]

@[simp]
theorem prodFinsuppNatEquivFinsupp_apply_zero (R : Type*) [Ring R] (p : R × (ℕ →₀ R)) :
    prodFinsuppNatEquivFinsupp R p 0 = p.1 := by
  have hn : 0 ∉ Set.range Nat.succ := by simp
  simp [prodFinsuppNatEquivFinsupp, Finsupp.mapDomain_of_notMem_range p.2 0 hn]

@[simp]
theorem prodFinsuppNatEquivFinsupp_apply_succ (R : Type*) [Ring R] (p : R × (ℕ →₀ R)) (n : ℕ) :
    prodFinsuppNatEquivFinsupp R p (n + 1) = p.2 n := by
  simp [prodFinsuppNatEquivFinsupp,
    Finsupp.mapDomain_apply_of_injective Nat.succ_injective p.2 n]

@[simp]
theorem prodFinsuppNatEquivFinsupp_symm_fst (R : Type*) [Ring R] (h : ℕ →₀ R) :
    ((prodFinsuppNatEquivFinsupp R).symm h).1 = h 0 := by
  rfl

@[simp]
theorem prodFinsuppNatEquivFinsupp_symm_snd_apply (R : Type*) [Ring R] (h : ℕ →₀ R) (n : ℕ) :
    ((prodFinsuppNatEquivFinsupp R).symm h).2 n = h (n + 1) := by
  rfl

/-- Canonical `R`-linear isomorphism `C(OnePoint ℕ, R) ≃ₗ[R] (ℕ →₀ R)` for any discrete ring
`R`, mapping `f` to `0 ↦ f ∞` and `n + 1 ↦ f n - f ∞`. -/
noncomputable def continuousOnePointNatIsoFinsupp (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] :
    C(OnePoint ℕ, R) ≃ₗ[R] (ℕ →₀ R) :=
  (continuousOnePointNatSplit R).trans (prodFinsuppNatEquivFinsupp R)

@[simp]
theorem continuousOnePointNatIsoFinsupp_apply_zero (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (f : C(OnePoint ℕ, R)) :
    continuousOnePointNatIsoFinsupp R f 0 = f ∞ := by
  simp [continuousOnePointNatIsoFinsupp]

@[simp]
theorem continuousOnePointNatIsoFinsupp_apply_succ (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (f : C(OnePoint ℕ, R)) (n : ℕ) :
    continuousOnePointNatIsoFinsupp R f (n + 1) = f n - f ∞ := by
  simp [continuousOnePointNatIsoFinsupp]

@[simp]
theorem continuousOnePointNatIsoFinsupp_symm_apply_infty (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (h : ℕ →₀ R) :
    ((continuousOnePointNatIsoFinsupp R).symm h) ∞ = h 0 := by
  simp [continuousOnePointNatIsoFinsupp]

@[simp]
theorem continuousOnePointNatIsoFinsupp_symm_apply_coe (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (h : ℕ →₀ R) (n : ℕ) :
    ((continuousOnePointNatIsoFinsupp R).symm h) n = h 0 + h (n + 1) := by
  simp [continuousOnePointNatIsoFinsupp]

@[simp]
theorem continuousOnePointNatIsoFinsupp_const (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (c : R) :
    continuousOnePointNatIsoFinsupp R (ContinuousMap.const (OnePoint ℕ) c) =
      Finsupp.single 0 c := by
  ext n
  cases n with
  | zero => simp
  | succ k => simp

@[simp]
theorem continuousOnePointNatIsoFinsupp_toOnePoint (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (g : C₀(ℕ, R)) :
    continuousOnePointNatIsoFinsupp R g.toOnePoint =
      (zeroAtInftyNatIsoFinsupp R g).mapDomain Nat.succ := by
  ext n
  cases n with
  | zero =>
    have hn : 0 ∉ Set.range Nat.succ := by simp
    simp [Finsupp.mapDomain_of_notMem_range _ 0 hn]
  | succ k =>
    simp [Finsupp.mapDomain_apply_of_injective Nat.succ_injective]

/-- Canonical `R`-linear isomorphism `C(OnePoint ℕ, R) ≃ₗ[R] DirectSum ℕ (fun _ ↦ R)` for any
discrete ring `R`. -/
noncomputable def continuousOnePointNatIsoDirectSum (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] :
    C(OnePoint ℕ, R) ≃ₗ[R] DirectSum ℕ (fun _ ↦ R) :=
  (continuousOnePointNatIsoFinsupp R).trans (finsuppLEquivDirectSum R R ℕ)

@[simp]
theorem continuousOnePointNatIsoDirectSum_apply (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (f : C(OnePoint ℕ, R)) (n : ℕ) :
    continuousOnePointNatIsoDirectSum R f n = continuousOnePointNatIsoFinsupp R f n := by
  simp [continuousOnePointNatIsoDirectSum, finsuppLEquivDirectSum_apply]

/-- Evaluation at `∞` as an `R`-linear map `C(OnePoint ℕ, R) →ₗ[R] R`. -/
noncomputable def evalAtInftyLinearMap (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] :
    C(OnePoint ℕ, R) →ₗ[R] R where
  toFun f := f ∞
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalAtInftyLinearMap_apply (R : Type*) [Ring R] [TopologicalSpace R] [DiscreteTopology R]
    (f : C(OnePoint ℕ, R)) :
    evalAtInftyLinearMap R f = f ∞ := by
  rfl

/-- The kernel of evaluation at `∞` on `C(OnePoint ℕ, R)` is canonically `R`-linearly isomorphic
to `C₀(ℕ, R)`. -/
noncomputable def evalAtInftyKerEquivZeroAtInfty (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] :
    LinearMap.ker (evalAtInftyLinearMap R) ≃ₗ[R] C₀(ℕ, R) where
  toFun f := f.1.toZeroAtInfty
  invFun g := ⟨g.toOnePoint, by simp⟩
  left_inv f := by
    have hf : f.1 ∞ = 0 := f.2
    apply Subtype.ext
    ext x
    induction x using OnePoint.rec
    · simp [hf]
    · simp [hf]
  right_inv g := by ext n; simp
  map_add' f₁ f₂ := by ext n; simp
  map_smul' r f := by ext n; simp

@[simp]
theorem evalAtInftyKerEquivZeroAtInfty_apply (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (f : LinearMap.ker (evalAtInftyLinearMap R)) (n : ℕ) :
    evalAtInftyKerEquivZeroAtInfty R f n = f.1 n := by
  have hf : f.1 ∞ = 0 := f.2
  simp [evalAtInftyKerEquivZeroAtInfty, hf]

@[simp]
theorem evalAtInftyKerEquivZeroAtInfty_symm_coe (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (g : C₀(ℕ, R)) :
    ((evalAtInftyKerEquivZeroAtInfty R).symm g : C(OnePoint ℕ, R)) = g.toOnePoint := by
  rfl

/-- The kernel of evaluation at `∞` on `C(OnePoint ℕ, R)` is canonically `R`-linearly isomorphic
to `ℕ →₀ R`. -/
noncomputable def evalAtInftyKerEquivFinsupp (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] :
    LinearMap.ker (evalAtInftyLinearMap R) ≃ₗ[R] (ℕ →₀ R) :=
  (evalAtInftyKerEquivZeroAtInfty R).trans (zeroAtInftyNatIsoFinsupp R)

@[simp]
theorem evalAtInftyKerEquivFinsupp_apply (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (f : LinearMap.ker (evalAtInftyLinearMap R)) (n : ℕ) :
    evalAtInftyKerEquivFinsupp R f n = f.1 n := by
  simp [evalAtInftyKerEquivFinsupp]

@[simp]
theorem evalAtInftyKerEquivFinsupp_symm_apply_coe (R : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (u : ℕ →₀ R) (n : ℕ) :
    ((evalAtInftyKerEquivFinsupp R).symm u : C(OnePoint ℕ, R)) n = u n := by
  rfl

private lemma discreteTopology_int : DiscreteTopology ℤ :=
  inferInstance

/-- Additive splitting `C(OnePoint ℕ, ℤ) ≃+ ℤ × (ℕ →₀ ℤ)`. -/
noncomputable def continuousOnePointNatIntEquivProd : C(OnePoint ℕ, ℤ) ≃+ ℤ × (ℕ →₀ ℤ) :=
  (continuousOnePointNatSplit ℤ).toAddEquiv

/-- Additive isomorphism `C(OnePoint ℕ, ℤ) ≃+ (ℕ →₀ ℤ)`. -/
noncomputable def continuousOnePointNatIntEquivFinsupp : C(OnePoint ℕ, ℤ) ≃+ (ℕ →₀ ℤ) :=
  (continuousOnePointNatIsoFinsupp ℤ).toAddEquiv

@[simp]
theorem continuousOnePointNatIntEquivFinsupp_apply_zero (f : C(OnePoint ℕ, ℤ)) :
    continuousOnePointNatIntEquivFinsupp f 0 = f ∞ :=
  continuousOnePointNatIsoFinsupp_apply_zero ℤ f

@[simp]
theorem continuousOnePointNatIntEquivFinsupp_apply_succ (f : C(OnePoint ℕ, ℤ)) (n : ℕ) :
    continuousOnePointNatIntEquivFinsupp f (n + 1) = f n - f ∞ :=
  continuousOnePointNatIsoFinsupp_apply_succ ℤ f n

@[simp]
theorem continuousOnePointNatIntEquivFinsupp_symm_apply_infty (h : ℕ →₀ ℤ) :
    (continuousOnePointNatIntEquivFinsupp.symm h) ∞ = h 0 :=
  continuousOnePointNatIsoFinsupp_symm_apply_infty ℤ h

@[simp]
theorem continuousOnePointNatIntEquivFinsupp_symm_apply_coe (h : ℕ →₀ ℤ) (n : ℕ) :
    (continuousOnePointNatIntEquivFinsupp.symm h) n = h 0 + h (n + 1) :=
  continuousOnePointNatIsoFinsupp_symm_apply_coe ℤ h n

/-- Additive isomorphism `C(ℕ∪{∞}, ℤ) ≃+ (ℕ →₀ ℤ)`. -/
noncomputable def continuousNatUnionInftyIntEquivFinsupp : C(ℕ∪{∞}, ℤ) ≃+ (ℕ →₀ ℤ) :=
  continuousOnePointNatIntEquivFinsupp

/-- Additive isomorphism `C(ℕ∪{∞}, ℤ) ≃+ DirectSum ℕ (fun _ ↦ ℤ)`. -/
noncomputable def continuousNatUnionInftyIntEquivDirectSum :
    C(ℕ∪{∞}, ℤ) ≃+ DirectSum ℕ (fun _ ↦ ℤ) :=
  (continuousOnePointNatIsoDirectSum ℤ).toAddEquiv

/-- Additive isomorphism `C₀(ℕ, ℤ) ≃+ (ℕ →₀ ℤ)`. -/
noncomputable def zeroAtInftyNatIntEquivFinsupp : C₀(ℕ, ℤ) ≃+ (ℕ →₀ ℤ) :=
  (zeroAtInftyNatIsoFinsupp ℤ).toAddEquiv

/-- Evaluation at `∞` as an additive group homomorphism `C(OnePoint ℕ, ℤ) →+ ℤ`. -/
noncomputable def evalAtInftyIntHom : C(OnePoint ℕ, ℤ) →+ ℤ :=
  (evalAtInftyLinearMap ℤ).toAddMonoidHom

@[simp]
theorem evalAtInftyIntHom_apply (f : C(OnePoint ℕ, ℤ)) :
    evalAtInftyIntHom f = f ∞ := by
  rfl

/-- Additive isomorphism between the kernel of evaluation at `∞` on `C(OnePoint ℕ, ℤ)` and
`C₀(ℕ, ℤ)`. -/
noncomputable def evalAtInftyIntKerEquivZeroAtInfty :
    AddMonoidHom.ker evalAtInftyIntHom ≃+ C₀(ℕ, ℤ) :=
  (evalAtInftyKerEquivZeroAtInfty ℤ).toAddEquiv

/-- Additive isomorphism between the kernel of evaluation at `∞` on `C(OnePoint ℕ, ℤ)` and
`ℕ →₀ ℤ`. -/
noncomputable def evalAtInftyIntKerEquivFinsupp :
    AddMonoidHom.ker evalAtInftyIntHom ≃+ (ℕ →₀ ℤ) :=
  (evalAtInftyKerEquivFinsupp ℤ).toAddEquiv

end NullSequenceSplitting

/-! ## Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Constant function `1` on `OnePoint ℕ` valued in `ℤ`. -/
noncomputable def onePointNatConstOne : C(OnePoint ℕ, ℤ) :=
  ContinuousMap.const (OnePoint ℕ) 1

@[simp]
theorem onePointNatConstOne_apply (x : OnePoint ℕ) : onePointNatConstOne x = 1 := by
  rfl

@[simp]
theorem continuousOnePointNatIntEquivFinsupp_constOne :
    continuousOnePointNatIntEquivFinsupp onePointNatConstOne = Finsupp.single 0 1 :=
  continuousOnePointNatIsoFinsupp_const ℤ 1

/-- Indicator function of `0 : ℕ` inside `C(OnePoint ℕ, ℤ)`, vanishing at `∞` and at all
`n ≥ 1`. -/
noncomputable def onePointNatIndicatorZero : C(OnePoint ℕ, ℤ) :=
  ((zeroAtInftyNatIsoFinsupp ℤ).symm (Finsupp.single 0 (1 : ℤ))).toOnePoint

@[simp]
theorem onePointNatIndicatorZero_infty : onePointNatIndicatorZero ∞ = 0 := by
  rfl

@[simp]
theorem onePointNatIndicatorZero_zero : onePointNatIndicatorZero (0 : ℕ) = 1 := by
  simp [onePointNatIndicatorZero]

@[simp]
theorem onePointNatIndicatorZero_succ (n : ℕ) : onePointNatIndicatorZero (n + 1 : ℕ) = 0 := by
  simp [onePointNatIndicatorZero]

@[simp]
theorem continuousOnePointNatIntEquivFinsupp_indicatorZero :
    continuousOnePointNatIntEquivFinsupp onePointNatIndicatorZero = Finsupp.single 1 1 := by
  simp [onePointNatIndicatorZero, continuousOnePointNatIntEquivFinsupp, Finsupp.mapDomain_single]

theorem onePointNatConstOne_ne_indicatorZero :
    onePointNatConstOne ≠ onePointNatIndicatorZero := by
  intro h
  have hval := congrArg (fun f : C(OnePoint ℕ, ℤ) ↦ f ∞) h
  simp at hval

/-- `ℕ∪{∞}` is a nonempty, nontrivial, infinite, metrizable light profinite space. -/
theorem natUnionInfty_nonempty_nontrivial_infinite_metrizable :
    Nonempty ℕ∪{∞} ∧ Nontrivial ℕ∪{∞} ∧ Infinite ℕ∪{∞} ∧ MetrizableSpace ℕ∪{∞} := by
  have hne : Nonempty ℕ∪{∞} := ⟨∞⟩
  have hnt : Nontrivial ℕ∪{∞} := ⟨⟨(0 : ℕ), ∞, OnePoint.coe_ne_infty 0⟩⟩
  have hinf : Infinite ℕ∪{∞} := inferInstance
  have hmet : MetrizableSpace ℕ∪{∞} := lightProfinite_metrizableSpace ℕ∪{∞}
  exact ⟨hne, hnt, hinf, hmet⟩

/-- Concrete non-vacuity and sharpness witness bundling:
1. `ℕ∪{∞}` as a nonempty, nontrivial, infinite, metrizable light profinite quotient of
   `cantorLightProfinite` (and receiving an epimorphism in `LightCondSet.{0}`);
2. `nullSequenceFreeAb` as internally projective and nonzero with a nonzero probe to discrete
   `ℤ`;
3. explicit nontriviality and constant/null-sequence splitting witnesses in
   `C(OnePoint ℕ, ℤ) ≃+ (ℕ →₀ ℤ)`. -/
private theorem cantorNullSequence_lightCondensed_witness :
    Nonempty ℕ∪{∞} ∧ Nontrivial ℕ∪{∞} ∧ Infinite ℕ∪{∞} ∧ MetrizableSpace ℕ∪{∞} ∧
      (∃ π : cantorLightProfinite ⟶ ℕ∪{∞},
        Epi π ∧ EffectiveEpi π ∧ Function.Surjective π ∧ Topology.IsQuotientMap π ∧
          Epi (lightProfiniteToLightCondSet.map π)) ∧
      InternallyProjective nullSequenceFreeAb ∧
      ¬ IsZero nullSequenceFreeAb ∧
      (∃ φ : nullSequenceFreeAb ⟶ discreteIntLightCondAb, φ ≠ 0) ∧
      (continuousOnePointNatIntEquivFinsupp onePointNatConstOne = Finsupp.single 0 1 ∧
        continuousOnePointNatIntEquivFinsupp onePointNatIndicatorZero = Finsupp.single 1 1 ∧
        onePointNatConstOne ≠ onePointNatIndicatorZero ∧
        onePointNatIndicatorZero ∞ = 0) := by
  obtain ⟨hne, hnt, hinf, hmet⟩ := natUnionInfty_nonempty_nontrivial_infinite_metrizable
  obtain ⟨π, hepi, heff, hsurj, hquot⟩ := cantorLightProfinite_exists_epi ℕ∪{∞}
  have : Epi π := hepi
  refine ⟨hne, hnt, hinf, hmet, ⟨π, hepi, heff, hsurj, hquot, inferInstance⟩,
    nullSequenceFreeAb_internallyProjective, nullSequenceFreeAb_not_isZero,
    nullSequenceFreeAb_exists_nonzero_discreteInt_probe,
    continuousOnePointNatIntEquivFinsupp_constOne,
    continuousOnePointNatIntEquivFinsupp_indicatorZero,
    onePointNatConstOne_ne_indicatorZero, onePointNatIndicatorZero_infty⟩

end Witnesses

end PaperLib.Condensed.ProfiniteLightQcqs
