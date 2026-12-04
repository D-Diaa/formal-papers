/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cech.DoubleComplex
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Sets.OpenCover
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.Singular.Basic
import TauCeti.Topology.Category.TopCat.Cech.Nerve
import TauCeti.Topology.Category.TopCat.Subspace

/-!
# Čech–Singular Bicomplex Bridge to Mayer–Vietoris Sequences

This module bridges the unnormalized Čech--singular bicomplex
`TauCeti.TopCat.openCoverSingularBicomplex` and total complex
`TauCeti.TopCat.openCoverSingularTotal` with the two-set Mayer--Vietoris sequence from
`TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic`.

## Main declarations

- `twoOpenCover`, `isOpenCover_twoOpenCover_iff`,
  `interior_union_eq_univ_of_isOpenCover_twoOpenCover`: two-set open cover packaging and criteria.
- `twoOpenCoverChainComplexZeroIso` and `twoOpenCover_singularBicomplex_mvIso`: chain-level and
  homology-level biproduct decompositions of the degree-`0` Čech column intertwining augmentation
  with `SSet.mayerVietorisFromBiprod`.
- `twoOpenCoverInterToNerveOne` and `twoOpenCoverInterChainToColumnZero`: off-diagonal inclusion
  of `U ∩ V` into the degree-`1` Čech nerve recovering `SSet.mayerVietorisToBiprod` via `d 1 0`.
- `twoOpenCover_singularAugmentation_exactAtSpace`, `exactAtColumnZero`, `exactAtInter`, and
  `epi_openCoverSingularAugmentation_homology_zero`: exactness against `TopCat.mayerVietorisδ` and
  degree-zero augmentation surjectivity.
- `openCoverSingularBicomplexMap_functorial`, `openCoverRefinementBicomplexMap`,
  `openCoverRefinementTotalMap`, and augmentation naturality.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace Opposite
open scoped Simplicial

universe v w u

namespace AlgebraicTopology.LocalOrientCechMVInterop

section TwoOpenCover

variable {X : Type u} [TopologicalSpace X] (U V : Opens X)

/-- Packages two open sets `U, V : Opens X` as a `ULift.{u} (Fin 2)`-indexed family of opens. -/
@[expose] def twoOpenCover : ULift.{u} (Fin 2) → Opens X := fun i ↦ ![U, V] i.down

/-- Definitional unfolding of `twoOpenCover`. -/
theorem twoOpenCover_def : twoOpenCover U V = fun i ↦ ![U, V] i.down := rfl

/-- Evaluation of `twoOpenCover U V` at `ULift.up 0` yields `U`. -/
@[simp] theorem twoOpenCover_up_zero : twoOpenCover U V (ULift.up 0) = U := rfl

/-- Evaluation of `twoOpenCover U V` at `ULift.up 1` yields `V`. -/
@[simp] theorem twoOpenCover_up_one : twoOpenCover U V (ULift.up 1) = V := rfl

/-- Evaluation of `twoOpenCover U V` at any index `i : ULift.{u} (Fin 2)`. -/
theorem twoOpenCover_apply (i : ULift.{u} (Fin 2)) : twoOpenCover U V i = ![U, V] i.down := rfl

/-- The supremum of `twoOpenCover U V` in `Opens X` is `U ⊔ V`. -/
theorem iSup_twoOpenCover : (⨆ i, twoOpenCover U V i) = U ⊔ V :=
  le_antisymm (iSup_le fun ⟨i⟩ ↦ by fin_cases i; exacts [le_sup_left, le_sup_right])
    (sup_le (le_iSup_of_le (ULift.up 0) (by simp)) (le_iSup_of_le (ULift.up 1) (by simp)))

/-- The union of the underlying sets of `twoOpenCover U V` equals `(U : Set X) ∪ (V : Set X)`. -/
theorem iUnion_coe_twoOpenCover :
    (⋃ i, (twoOpenCover U V i : Set X)) = (U : Set X) ∪ (V : Set X) := by
  have h := congrArg (fun W : Opens X ↦ (W : Set X)) (iSup_twoOpenCover U V)
  rwa [Opens.coe_iSup, Opens.coe_sup] at h

/-- `twoOpenCover U V` is an open cover of `X` if and only if
`(U : Set X) ∪ (V : Set X) = Set.univ`. -/
theorem isOpenCover_twoOpenCover_iff :
    IsOpenCover (twoOpenCover U V) ↔ (U : Set X) ∪ (V : Set X) = Set.univ := by
  rw [IsOpenCover, iSup_twoOpenCover, ← SetLike.coe_set_eq, Opens.coe_sup, Opens.coe_top]

/-- `twoOpenCover U V` is an open cover of `X` if and only if `U ⊔ V = ⊤`. -/
theorem isOpenCover_twoOpenCover_iff_sup : IsOpenCover (twoOpenCover U V) ↔ U ⊔ V = ⊤ := by
  rw [IsOpenCover, iSup_twoOpenCover]

/-- An open cover `IsOpenCover (twoOpenCover U V)` yields the interior-cover condition
`interior (U : Set X) ∪ interior (V : Set X) = Set.univ`. -/
theorem interior_union_eq_univ_of_isOpenCover_twoOpenCover {U V : Opens X}
    (hcov : IsOpenCover (twoOpenCover U V)) :
    interior (U : Set X) ∪ interior (V : Set X) = Set.univ := by
  rw [U.isOpen.interior_eq, V.isOpen.interior_eq]; exact (isOpenCover_twoOpenCover_iff U V).1 hcov

end TwoOpenCover

section NerveZero

/-- Canonical isomorphism between the degree-`0` Čech nerve object of an open family `W` and
the disjoint union `TopCat.of (Σ i, W i)`. -/
def openCoverCechNerveZeroIso {X : TopCat.{u}} {ι : Type u} (W : ι → Opens X) :
    (TauCeti.TopCat.openCoverArrow W).cechNerve.obj (op ⦋0⦌) ≅ TopCat.of (Σ i, W i) where
  hom := WidePullback.π _ 0
  inv := WidePullback.lift (TauCeti.TopCat.openCoverMap W) (fun _ ↦ 𝟙 _)
    (fun _ ↦ Category.id_comp _)
  hom_inv_id := by
    apply WidePullback.hom_ext
    · intro j; fin_cases j; simp
    · simp
  inv_hom_id := by simp

@[reassoc (attr := simp)]
theorem openCoverCechNerveZeroIso_hom_comp_openCoverMap
    {X : TopCat.{u}} {ι : Type u} (W : ι → Opens X) :
    (openCoverCechNerveZeroIso W).hom ≫ TauCeti.TopCat.openCoverMap W =
      (TauCeti.TopCat.openCoverArrow W).augmentedCechNerve.hom.app (op ⦋0⦌) :=
  WidePullback.π_arrow (fun _ : Fin 1 ↦ TauCeti.TopCat.openCoverMap W) 0

@[reassoc]
theorem openCoverCechNerveZeroIso_inv_comp_aug
    {X : TopCat.{u}} {ι : Type u} (W : ι → Opens X) :
    (openCoverCechNerveZeroIso W).inv ≫
        (TauCeti.TopCat.openCoverArrow W).augmentedCechNerve.hom.app (op ⦋0⦌) =
      TauCeti.TopCat.openCoverMap W := by
  change WidePullback.lift (TauCeti.TopCat.openCoverMap W) (fun _ ↦ 𝟙 _) _ ≫
      WidePullback.base _ = TauCeti.TopCat.openCoverMap W
  simp

@[reassoc]
theorem openCoverCechNerveZeroIso_inv_comp_pi_zero
    {X : TopCat.{u}} {ι : Type u} (W : ι → Opens X) :
    (openCoverCechNerveZeroIso W).inv ≫ WidePullback.π _ 0 =
      𝟙 (TopCat.of (Σ i, W i)) := by simp [openCoverCechNerveZeroIso]

/-- Canonical inclusion of `U` as the `0`-th summand of the disjoint union
`TopCat.of (Σ i : ULift.{u} (Fin 2), twoOpenCover U V i)`. -/
def twoOpenCoverInl {X : TopCat.{u}} (U V : Opens X) :
    TopCat.of ↥(U : Set X) ⟶ TopCat.of (Σ i : ULift.{u} (Fin 2), twoOpenCover U V i) :=
  TopCat.ofHom
    { toFun := fun x ↦ ⟨ULift.up 0, ⟨x.1, x.2⟩⟩
      continuous_toFun := continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _) }

/-- Canonical inclusion of `V` as the `1`-st summand of the disjoint union
`TopCat.of (Σ i : ULift.{u} (Fin 2), twoOpenCover U V i)`. -/
def twoOpenCoverInr {X : TopCat.{u}} (U V : Opens X) :
    TopCat.of ↥(V : Set X) ⟶ TopCat.of (Σ i : ULift.{u} (Fin 2), twoOpenCover U V i) :=
  TopCat.ofHom
    { toFun := fun y ↦ ⟨ULift.up 1, ⟨y.1, y.2⟩⟩
      continuous_toFun := continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _) }

@[reassoc (attr := simp)]
theorem twoOpenCoverInl_comp_openCoverMap {X : TopCat.{u}} (U V : Opens X) :
    twoOpenCoverInl U V ≫ TauCeti.TopCat.openCoverMap (twoOpenCover U V) =
      TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X)) := by
  ext x; exact TauCeti.TopCat.openCoverMap_apply (twoOpenCover U V) _

@[reassoc (attr := simp)]
theorem twoOpenCoverInr_comp_openCoverMap {X : TopCat.{u}} (U V : Opens X) :
    twoOpenCoverInr U V ≫ TauCeti.TopCat.openCoverMap (twoOpenCover U V) =
      TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)) := by
  ext y; exact TauCeti.TopCat.openCoverMap_apply (twoOpenCover U V) _

/-- The binary cofan in `TopCat` exhibiting `TopCat.of (Σ i, twoOpenCover U V i)` as the
disjoint union of `U` and `V`. -/
def twoOpenCoverZeroCofan {X : TopCat.{u}} (U V : Opens X) :
    BinaryCofan (TopCat.of ↥(U : Set X)) (TopCat.of ↥(V : Set X)) :=
  BinaryCofan.mk (twoOpenCoverInl U V) (twoOpenCoverInr U V)

private lemma toSSet_map_twoOpenCoverInl_injective {X : TopCat.{u}} (U V : Opens X)
    (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((TopCat.toSSet.map (twoOpenCoverInl U V)).app k) := fun _ _ h ↦
  ((TopCat.of ↥(U : Set X)).toSSetObjEquiv k).injective <| ContinuousMap.ext fun z ↦ Subtype.ext <|
    by
      have h' := congrArg (fun σ ↦ ((TopCat.of _).toSSetObjEquiv k σ z).2.1) h
      rwa [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
        TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at h'

private lemma toSSet_map_twoOpenCoverInr_injective {X : TopCat.{u}} (U V : Opens X)
    (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((TopCat.toSSet.map (twoOpenCoverInr U V)).app k) := fun _ _ h ↦
  ((TopCat.of ↥(V : Set X)).toSSetObjEquiv k).injective <| ContinuousMap.ext fun z ↦ Subtype.ext <|
    by
      have h' := congrArg (fun σ ↦ ((TopCat.of _).toSSetObjEquiv k σ z).2.1) h
      rwa [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
        TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at h'

private lemma toSSet_map_twoOpenCover_inl_ne_inr {X : TopCat.{u}} (U V : Opens X)
    (k : SimplexCategoryᵒᵖ)
    (a : (TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).obj k)
    (b : (TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).obj k) :
    (TopCat.toSSet.map (twoOpenCoverInl U V)).app k a ≠
      (TopCat.toSSet.map (twoOpenCoverInr U V)).app k b := by
  intro h
  have hz := congrArg
    (fun σ ↦ ((TopCat.of _).toSSetObjEquiv k σ (Convexity.StdSimplex.single 0)).1.down) h
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
    TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at hz
  change (0 : Fin 2) = 1 at hz
  exact absurd hz Fin.zero_ne_one

private lemma toSSet_twoOpenCover_mem_range {X : TopCat.{u}} (U V : Opens X)
    (k : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of (Σ i : ULift.{u} (Fin 2), twoOpenCover U V i))).obj k) :
    (∃ a, (TopCat.toSSet.map (twoOpenCoverInl U V)).app k a = σ) ∨
      (∃ b, (TopCat.toSSet.map (twoOpenCoverInr U V)).app k b = σ) := by
  let g := (TopCat.of (Σ i : ULift.{u} (Fin 2), twoOpenCover U V i)).toSSetObjEquiv k σ
  obtain ⟨⟨i⟩, l', hlcont, hl⟩ := g.continuous.exists_lift_sigma
  fin_cases i
  · left
    refine ⟨((TopCat.of ↥(U : Set X)).toSSetObjEquiv k).symm
      ⟨fun z ↦ ⟨(l' z).1, (l' z).2⟩, (continuous_subtype_val.comp hlcont).subtype_mk _⟩, ?_⟩
    apply ((TopCat.of _).toSSetObjEquiv k).injective
    refine ContinuousMap.ext fun z ↦ ?_
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply,
      Equiv.apply_symm_apply]
    exact (congrFun hl z).symm
  · right
    refine ⟨((TopCat.of ↥(V : Set X)).toSSetObjEquiv k).symm
      ⟨fun z ↦ ⟨(l' z).1, (l' z).2⟩, (continuous_subtype_val.comp hlcont).subtype_mk _⟩, ?_⟩
    apply ((TopCat.of _).toSSetObjEquiv k).injective
    refine ContinuousMap.ext fun z ↦ ?_
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply,
      Equiv.apply_symm_apply]
    exact (congrFun hl z).symm

/-- The singular simplicial set functor `TopCat.toSSet` carries `twoOpenCoverZeroCofan U V` to
a colimit binary cofan in `SSet.{u}`. -/
def isColimitToSSetTwoOpenCoverZeroCofan {X : TopCat.{u}} (U V : Opens X) :
    IsColimit (TopCat.toSSet.mapCocone (twoOpenCoverZeroCofan U V)) := by
  classical
  refine evaluationJointlyReflectsColimits _ fun k ↦ ?_
  refine (isColimitMapCoconeBinaryCofanEquiv
    (TopCat.toSSet ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj k)
    (twoOpenCoverInl U V) (twoOpenCoverInr U V)).symm ?_
  refine BinaryCofan.isColimitMk
    (fun s ↦ ↾fun σ ↦
      if h : ∃ a, (TopCat.toSSet.map (twoOpenCoverInl U V)).app k a = σ then s.inl h.choose
      else s.inr ((toSSet_twoOpenCover_mem_range U V k σ).resolve_left h).choose)
    (fun s ↦ by
      ext a
      change (if h : ∃ a', (TopCat.toSSet.map (twoOpenCoverInl U V)).app k a' =
          (TopCat.toSSet.map (twoOpenCoverInl U V)).app k a then s.inl h.choose
        else s.inr _) = s.inl a
      split_ifs with h
      · exact congrArg (ConcreteCategory.hom s.inl)
          (toSSet_map_twoOpenCoverInl_injective U V k h.choose_spec)
      · exact False.elim (h ⟨a, rfl⟩))
    (fun s ↦ by
      ext b
      change (if h : ∃ a, (TopCat.toSSet.map (twoOpenCoverInl U V)).app k a =
          (TopCat.toSSet.map (twoOpenCoverInr U V)).app k b then s.inl h.choose
        else s.inr ((toSSet_twoOpenCover_mem_range U V k _).resolve_left h).choose) = s.inr b
      split_ifs with h
      · exact False.elim (toSSet_map_twoOpenCover_inl_ne_inr U V k _ _ h.choose_spec)
      · exact congrArg (ConcreteCategory.hom s.inr)
          (toSSet_map_twoOpenCoverInr_injective U V k
            ((toSSet_twoOpenCover_mem_range U V k _).resolve_left h).choose_spec))
    (fun s m h₁ h₂ ↦ by
      ext σ
      change m σ =
        if h : ∃ a, (TopCat.toSSet.map (twoOpenCoverInl U V)).app k a = σ then s.inl h.choose
        else s.inr ((toSSet_twoOpenCover_mem_range U V k σ).resolve_left h).choose
      split_ifs with h
      · exact (congrArg (ConcreteCategory.hom m) h.choose_spec).symm.trans
          (ConcreteCategory.congr_hom h₁ h.choose)
      · have h' := (toSSet_twoOpenCover_mem_range U V k σ).resolve_left h
        exact (congrArg (ConcreteCategory.hom m) h'.choose_spec).symm.trans
          (ConcreteCategory.congr_hom h₂ h'.choose))

end NerveZero

section ColumnZeroBiprod

variable {X : TopCat.{u}} (U V : Opens X)
  {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- Left inclusion of singular chains of `U` into the degree-`0` Čech column
`(openCoverSingularBicomplex (twoOpenCover U V) R).X 0`. -/
def twoOpenCoverChainInl :
    (TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).chainComplex R ⟶
      (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 :=
  ((singularChainComplexFunctor.{u} C).obj R).map
    (twoOpenCoverInl U V ≫ (openCoverCechNerveZeroIso (twoOpenCover U V)).inv)

/-- Right inclusion of singular chains of `V` into the degree-`0` Čech column
`(openCoverSingularBicomplex (twoOpenCover U V) R).X 0`. -/
def twoOpenCoverChainInr :
    (TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).chainComplex R ⟶
      (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 :=
  ((singularChainComplexFunctor.{u} C).obj R).map
    (twoOpenCoverInr U V ≫ (openCoverCechNerveZeroIso (twoOpenCover U V)).inv)

private def isColimit_twoOpenCoverChainCofan :
    IsColimit (BinaryCofan.mk (twoOpenCoverChainInl U V R) (twoOpenCoverChainInr U V R)) := by
  have hc0 : IsColimit ((TopCat.toSSet ⋙ (SSet.chainComplexFunctor.{u} C).obj R).mapCocone
      (twoOpenCoverZeroCofan U V)) :=
    (isColimitOfPreserves ((SSet.chainComplexFunctor.{u} C).obj R)
      (isColimitToSSetTwoOpenCoverZeroCofan U V)).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp))
  have hc1 := (isColimitMapCoconeBinaryCofanEquiv
    (TopCat.toSSet ⋙ (SSet.chainComplexFunctor.{u} C).obj R)
    (twoOpenCoverInl U V) (twoOpenCoverInr U V)) hc0
  refine hc1.ofIsoColimit (Cocone.ext
    (((singularChainComplexFunctor.{u} C).obj R).mapIso
      (openCoverCechNerveZeroIso (twoOpenCover U V)).symm) ?_)
  rintro ⟨_ | _⟩
  · change ((singularChainComplexFunctor.{u} C).obj R).map (twoOpenCoverInl U V) ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          (openCoverCechNerveZeroIso (twoOpenCover U V)).inv =
      twoOpenCoverChainInl U V R
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  · change ((singularChainComplexFunctor.{u} C).obj R).map (twoOpenCoverInr U V) ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          (openCoverCechNerveZeroIso (twoOpenCover U V)).inv =
      twoOpenCoverChainInr U V R
    rw [← CategoryTheory.Functor.map_comp]
    rfl

/-- Extensionality for morphisms out of the degree-`0` Čech column on summands `U` and `V`. -/
theorem twoOpenCover_columnZero_hom_ext {T : ChainComplex C ℕ}
    {f g : (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 ⟶ T}
    (hl : twoOpenCoverChainInl U V R ≫ f = twoOpenCoverChainInl U V R ≫ g)
    (hr : twoOpenCoverChainInr U V R ≫ f = twoOpenCoverChainInr U V R ≫ g) : f = g := by
  refine (isColimit_twoOpenCoverChainCofan U V R).hom_ext ?_
  rintro ⟨_ | _⟩
  · exact hl
  · exact hr

private lemma twoOpenCover_aug_f_zero_eq [HasZeroObject C] :
    ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0 :
      (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 ⟶
        (TopCat.toSSet.obj X).chainComplex R) =
      ((singularChainComplexFunctor.{u} C).obj R).map
        ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).augmentedCechNerve.hom.app
          (op ⦋0⦌)) :=
  TauCeti.TopCat.openCoverSingularAugmentation_f_zero (twoOpenCover U V) R

private lemma singularChain_comp_aug_f_zero {Z : TopCat.{u}}
    (φ : Z ⟶ TopCat.of (Σ i : ULift.{u} (Fin 2), twoOpenCover U V i)) [HasZeroObject C] :
    ((singularChainComplexFunctor.{u} C).obj R).map
          (φ ≫ (openCoverCechNerveZeroIso (twoOpenCover U V)).inv) ≫
        ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0 :
          (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 ⟶
            (TopCat.toSSet.obj X).chainComplex R) =
      SSet.chainComplexMap
        (TopCat.toSSet.map (φ ≫ TauCeti.TopCat.openCoverMap (twoOpenCover U V))) R :=
  ((congrArg (((singularChainComplexFunctor.{u} C).obj R).map _ ≫ ·)
      (twoOpenCover_aug_f_zero_eq U V R)).trans
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (congrArg (((singularChainComplexFunctor.{u} C).obj R).map)
        ((Category.assoc _ _ _).trans
          (congrArg (φ ≫ ·) (openCoverCechNerveZeroIso_inv_comp_aug (twoOpenCover U V))))))).trans
    (TauCeti.singularChainComplexFunctor_obj_map R _)

section Biprod

variable [HasBinaryBiproducts C]

/-- Canonical chain-complex isomorphism identifying the degree-`0` Čech column
`((TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0)` with the binary
biproduct of the singular chain complexes of `U` and `V`. -/
def twoOpenCoverChainComplexZeroIso :
    (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 ≅
      (TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).chainComplex R ⊞
        (TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).chainComplex R :=
  (isColimit_twoOpenCoverChainCofan U V R).coconePointUniqueUpToIso
    (BinaryBiproduct.isColimit _ _)

@[reassoc (attr := simp)]
theorem twoOpenCoverChainInl_comp_zeroIso_hom :
    twoOpenCoverChainInl U V R ≫ (twoOpenCoverChainComplexZeroIso U V R).hom = biprod.inl :=
  (isColimit_twoOpenCoverChainCofan U V R).comp_coconePointUniqueUpToIso_hom
    (BinaryBiproduct.isColimit _ _) ⟨WalkingPair.left⟩

@[reassoc (attr := simp)]
theorem twoOpenCoverChainInr_comp_zeroIso_hom :
    twoOpenCoverChainInr U V R ≫ (twoOpenCoverChainComplexZeroIso U V R).hom = biprod.inr :=
  (isColimit_twoOpenCoverChainCofan U V R).comp_coconePointUniqueUpToIso_hom
    (BinaryBiproduct.isColimit _ _) ⟨WalkingPair.right⟩

@[reassoc]
theorem biprod_inl_comp_zeroIso_inv :
    biprod.inl ≫ (twoOpenCoverChainComplexZeroIso U V R).inv = twoOpenCoverChainInl U V R :=
  (isColimit_twoOpenCoverChainCofan U V R).comp_coconePointUniqueUpToIso_inv
    (BinaryBiproduct.isColimit _ _) ⟨WalkingPair.left⟩

@[reassoc]
theorem biprod_inr_comp_zeroIso_inv :
    biprod.inr ≫ (twoOpenCoverChainComplexZeroIso U V R).inv = twoOpenCoverChainInr U V R :=
  (isColimit_twoOpenCoverChainCofan U V R).comp_coconePointUniqueUpToIso_inv
    (BinaryBiproduct.isColimit _ _) ⟨WalkingPair.right⟩

@[reassoc]
theorem twoOpenCoverChainComplexZeroIso_inv_comp_aug [HasZeroObject C] :
    (twoOpenCoverChainComplexZeroIso U V R).inv ≫
        ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0 :
          (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 ⟶
            (TopCat.toSSet.obj X).chainComplex R) =
      biprod.desc
        (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X)))) R)
        (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))) R) := by
  apply biprod.hom_ext'
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (biprod_inl_comp_zeroIso_inv U V R)).trans
        ((singularChain_comp_aug_f_zero U V R (twoOpenCoverInl U V)).trans
          ((congrArg (fun f ↦ SSet.chainComplexMap (TopCat.toSSet.map f) R)
            (twoOpenCoverInl_comp_openCoverMap U V)).trans (biprod.inl_desc _ _).symm)))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (biprod_inr_comp_zeroIso_inv U V R)).trans
        ((singularChain_comp_aug_f_zero U V R (twoOpenCoverInr U V)).trans
          ((congrArg (fun f ↦ SSet.chainComplexMap (TopCat.toSSet.map f) R)
            (twoOpenCoverInr_comp_openCoverMap U V)).trans (biprod.inr_desc _ _).symm)))

@[reassoc]
theorem twoOpenCover_aug_eq_chainComplexZeroIso_hom_comp_desc [HasZeroObject C] :
    ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0 :
        (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 ⟶
          (TopCat.toSSet.obj X).chainComplex R) =
      (twoOpenCoverChainComplexZeroIso U V R).hom ≫
        biprod.desc
          (SSet.chainComplexMap
            (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X)))) R)
          (SSet.chainComplexMap
            (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))) R) :=
  (Iso.inv_comp_eq (twoOpenCoverChainComplexZeroIso U V R)).mp
    (twoOpenCoverChainComplexZeroIso_inv_comp_aug U V R)

end Biprod

end ColumnZeroBiprod

section HomologyBridge

variable {X : TopCat.{u}} (U V : Opens X)
  {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- Canonical isomorphism identifying the degree-`0` Čech column homology
`((TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0).homology q` with
`(TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).homology R q ⊞`
`(TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).homology R q`. -/
@[nolint defsWithUnderscore]
def twoOpenCover_singularBicomplex_mvIso (q : ℕ) :
    ((TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0).homology q ≅
      (TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).homology R q ⊞
        (TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).homology R q :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) q).mapIso
      (twoOpenCoverChainComplexZeroIso U V R) ≪≫
    HomologicalComplex.homologyBiprodIso
      ((TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).chainComplex R) q

/-- Definitional unfolding of `twoOpenCover_singularBicomplex_mvIso`. -/
theorem twoOpenCover_singularBicomplex_mvIso_def (q : ℕ) :
    twoOpenCover_singularBicomplex_mvIso U V R q =
      (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) q).mapIso
          (twoOpenCoverChainComplexZeroIso U V R) ≪≫
        HomologicalComplex.homologyBiprodIso
          ((TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).chainComplex R)
          ((TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).chainComplex R) q := by rfl

@[reassoc (attr := simp)]
theorem twoOpenCover_singularBicomplex_mvIso_hom_comp_mayerVietorisFromBiprod (q : ℕ) :
    (twoOpenCover_singularBicomplex_mvIso U V R q).hom ≫
        SSet.mayerVietorisFromBiprod R
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X))))
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))) q =
      HomologicalComplex.homologyMap
        ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0) q := by
  have hiso : (twoOpenCover_singularBicomplex_mvIso U V R q).hom =
      HomologicalComplex.homologyMap (twoOpenCoverChainComplexZeroIso U V R).hom q ≫
        (HomologicalComplex.homologyBiprodIso
          ((TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).chainComplex R)
          ((TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).chainComplex R) q).hom := by
    rw [twoOpenCover_singularBicomplex_mvIso_def]; rfl
  have hmv :
      SSet.mayerVietorisFromBiprod R
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X))))
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))) q =
        biprod.desc
          (HomologicalComplex.homologyMap
            (SSet.chainComplexMap
              (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X)))) R) q)
          (HomologicalComplex.homologyMap
            (SSet.chainComplexMap
              (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))) R) q) := by
    apply biprod.hom_ext'
    · rw [SSet.inl_mayerVietorisFromBiprod, biprod.inl_desc]
    · rw [SSet.inr_mayerVietorisFromBiprod, biprod.inr_desc]
  refine (congrArg₂ (· ≫ ·) hiso hmv).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·)
    (HomologicalComplex.homologyBiprodIso_hom_comp_biprod_desc_homologyMap q)).trans ?_
  refine (HomologicalComplex.homologyMap_comp _ _ q).symm.trans ?_
  exact congrArg (fun f ↦ HomologicalComplex.homologyMap f q)
    (twoOpenCover_aug_eq_chainComplexZeroIso_hom_comp_desc U V R).symm

@[reassoc]
theorem twoOpenCover_singularBicomplex_mvIso_inv_comp_aug (q : ℕ) :
    (twoOpenCover_singularBicomplex_mvIso U V R q).inv ≫
        HomologicalComplex.homologyMap
          ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0) q =
      SSet.mayerVietorisFromBiprod R
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X))))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))) q :=
  ((Iso.eq_inv_comp (twoOpenCover_singularBicomplex_mvIso U V R q)).2
    (twoOpenCover_singularBicomplex_mvIso_hom_comp_mayerVietorisFromBiprod U V R q)).symm

end HomologyBridge

section NerveOneInter

/-- Off-diagonal inclusion of `U ∩ V` into the degree-`1` Čech nerve object
`(openCoverArrow (twoOpenCover U V)).cechNerve.obj (op ⦋1⦌)`, sending `x ∈ U ∩ V` to
`((⟨1⟩, x ∈ V), (⟨0⟩, x ∈ U))` so that `δ 0 - δ 1` matches `(i_U, -i_V)`. -/
def twoOpenCoverInterToNerveOne {X : TopCat.{u}} (U V : Opens X) :
    TopCat.of ↥((U : Set X) ∩ (V : Set X)) ⟶
      (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.obj (op ⦋1⦌) :=
  WidePullback.lift (TopCat.ofHom (ContinuousMap.subtypeVal ((U : Set X) ∩ (V : Set X))))
    ![TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := (U : Set X)))) ≫
        twoOpenCoverInr U V,
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := (V : Set X)))) ≫
        twoOpenCoverInl U V]
    (fun j ↦ by fin_cases j <;> simp [Category.assoc, TopCat.ofHom_inclusion_comp_ofHom_subtypeVal])

@[reassoc (attr := simp)]
theorem twoOpenCoverInterToNerveOne_comp_δ_zero {X : TopCat.{u}} (U V : Opens X) :
    twoOpenCoverInterToNerveOne U V ≫
        (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 0 ≫
        (openCoverCechNerveZeroIso (twoOpenCover U V)).hom =
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := (V : Set X)))) ≫
        twoOpenCoverInl U V := by
  simp [twoOpenCoverInterToNerveOne, openCoverCechNerveZeroIso, SimplicialObject.δ,
    SimplexCategory.δ]

@[reassoc (attr := simp)]
theorem twoOpenCoverInterToNerveOne_comp_δ_one {X : TopCat.{u}} (U V : Opens X) :
    twoOpenCoverInterToNerveOne U V ≫
        (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 1 ≫
        (openCoverCechNerveZeroIso (twoOpenCover U V)).hom =
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := (U : Set X)))) ≫
        twoOpenCoverInr U V := by
  simp [twoOpenCoverInterToNerveOne, openCoverCechNerveZeroIso, SimplicialObject.δ,
    SimplexCategory.δ]

/-- Flipped off-diagonal inclusion `(⟨0⟩, x ∈ U), (⟨1⟩, x ∈ V)` into the degree-`1` Čech nerve. -/
def twoOpenCoverInterSwapToNerveOne {X : TopCat.{u}} (U V : Opens X) :
    TopCat.of ↥((U : Set X) ∩ (V : Set X)) ⟶
      (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.obj (op ⦋1⦌) :=
  WidePullback.lift (TopCat.ofHom (ContinuousMap.subtypeVal ((U : Set X) ∩ (V : Set X))))
    ![TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := (V : Set X)))) ≫
        twoOpenCoverInl U V,
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := (U : Set X)))) ≫
        twoOpenCoverInr U V]
    (fun j ↦ by fin_cases j <;> simp [Category.assoc, TopCat.ofHom_inclusion_comp_ofHom_subtypeVal])

@[reassoc (attr := simp)]
theorem twoOpenCoverInterSwapToNerveOne_comp_δ_zero {X : TopCat.{u}} (U V : Opens X) :
    twoOpenCoverInterSwapToNerveOne U V ≫
        (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 0 ≫
        (openCoverCechNerveZeroIso (twoOpenCover U V)).hom =
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := (U : Set X)))) ≫
        twoOpenCoverInr U V := by
  simp [twoOpenCoverInterSwapToNerveOne, openCoverCechNerveZeroIso, SimplicialObject.δ,
    SimplexCategory.δ]

@[reassoc (attr := simp)]
theorem twoOpenCoverInterSwapToNerveOne_comp_δ_one {X : TopCat.{u}} (U V : Opens X) :
    twoOpenCoverInterSwapToNerveOne U V ≫
        (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 1 ≫
        (openCoverCechNerveZeroIso (twoOpenCover U V)).hom =
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := (V : Set X)))) ≫
        twoOpenCoverInl U V := by
  simp [twoOpenCoverInterSwapToNerveOne, openCoverCechNerveZeroIso, SimplicialObject.δ,
    SimplexCategory.δ]

section ChainDiffPreadditive

variable {X : TopCat.{u}} (U V : Opens X)
  {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

private lemma openCoverSingularBicomplex_d_one_zero :
    (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).d 1 0 =
      ((singularChainComplexFunctor.{u} C).obj R).map
          ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 0) -
        ((singularChainComplexFunctor.{u} C).obj R).map
          ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 1) := by
  rw [TauCeti.TopCat.openCoverSingularBicomplex_d, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
  rw [← sub_eq_add_neg]
  exact congrArg₂ (· - ·)
    (TauCeti.TopCat.openCoverSingularNerve_δ (twoOpenCover U V) R 0 0)
    (TauCeti.TopCat.openCoverSingularNerve_δ (twoOpenCover U V) R 0 1)

private lemma chainMap_δ_comp_zeroIso_hom
    (φ : TopCat.of ↥((U : Set X) ∩ (V : Set X)) ⟶
      (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.obj (op ⦋1⦌))
    (j : Fin 2) [HasBinaryBiproducts C] :
    (((singularChainComplexFunctor.{u} C).obj R).map φ ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ j)) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      ((singularChainComplexFunctor.{u} C).obj R).map
          ((φ ≫ (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ j ≫
            (openCoverCechNerveZeroIso (twoOpenCover U V)).hom) ≫
            (openCoverCechNerveZeroIso (twoOpenCover U V)).inv) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom := by
  rw [← CategoryTheory.Functor.map_comp]
  congr 2
  simp

/-- Chain map from `C_*(U ∩ V; R)` into the degree-`0` Čech column induced by
`twoOpenCoverInterToNerveOne` followed by the horizontal Čech differential `d 1 0`. -/
def twoOpenCoverInterChainToColumnZero :
    (TopCat.toSSet.obj (TopCat.of ↥((U : Set X) ∩ (V : Set X)))).chainComplex R ⟶
      (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).X 0 :=
  ((singularChainComplexFunctor.{u} C).obj R).map (twoOpenCoverInterToNerveOne U V) ≫
    (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).d 1 0

/-- Definitional unfolding of `twoOpenCoverInterChainToColumnZero`. -/
theorem twoOpenCoverInterChainToColumnZero_def :
    twoOpenCoverInterChainToColumnZero U V R =
      ((singularChainComplexFunctor.{u} C).obj R).map (twoOpenCoverInterToNerveOne U V) ≫
        (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).d 1 0 := by rfl

@[reassoc]
theorem twoOpenCoverInterChainToColumnZero_comp_aug [HasZeroObject C] :
    twoOpenCoverInterChainToColumnZero U V R ≫
        (TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0 = 0 := by
  have hcomm :=
    (TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).comm 1 0
  have hzero :
      ((ChainComplex.single₀ (ChainComplex C ℕ)).obj
          (((singularChainComplexFunctor.{u} C).obj R).obj X)).d 1 0 = 0 :=
    HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 _ 1 0
  rw [hzero, comp_zero] at hcomm
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg ((((singularChainComplexFunctor.{u} C).obj R).map
    (twoOpenCoverInterToNerveOne U V)) ≫ ·) hcomm.symm).trans comp_zero

private lemma map_inl_comp_zeroIso_hom [HasBinaryBiproducts C] :
    ((singularChainComplexFunctor.{u} C).obj R).map
          ((TopCat.ofHom (ContinuousMap.inclusion
              (Set.inter_subset_left (s := (U : Set X)) (t := (V : Set X)))) ≫
            twoOpenCoverInl U V) ≫ (openCoverCechNerveZeroIso (twoOpenCover U V)).inv) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_left (s := (U : Set X)) (t := (V : Set X))))))
        R ≫ biprod.inl := by
  let ιU := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_left (s := (U : Set X)) (t := (V : Set X))))
  have h1 : ((singularChainComplexFunctor.{u} C).obj R).map
        ((ιU ≫ twoOpenCoverInl U V) ≫ (openCoverCechNerveZeroIso (twoOpenCover U V)).inv) =
      ((singularChainComplexFunctor.{u} C).obj R).map ιU ≫ twoOpenCoverChainInl U V R :=
    (congrArg (((singularChainComplexFunctor.{u} C).obj R).map) (Category.assoc _ _ _)).trans
      (CategoryTheory.Functor.map_comp _ _ _)
  exact (congrArg (· ≫ (twoOpenCoverChainComplexZeroIso U V R).hom) h1).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (twoOpenCoverChainInl_comp_zeroIso_hom U V R)).trans
        (congrArg (· ≫ biprod.inl) (TauCeti.singularChainComplexFunctor_obj_map R ιU))))

private lemma map_inr_comp_zeroIso_hom [HasBinaryBiproducts C] :
    ((singularChainComplexFunctor.{u} C).obj R).map
          ((TopCat.ofHom (ContinuousMap.inclusion
              (Set.inter_subset_right (s := (U : Set X)) (t := (V : Set X)))) ≫
            twoOpenCoverInr U V) ≫ (openCoverCechNerveZeroIso (twoOpenCover U V)).inv) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_right (s := (U : Set X)) (t := (V : Set X))))))
        R ≫ biprod.inr := by
  let ιV := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_right (s := (U : Set X)) (t := (V : Set X))))
  have h1 : ((singularChainComplexFunctor.{u} C).obj R).map
        ((ιV ≫ twoOpenCoverInr U V) ≫ (openCoverCechNerveZeroIso (twoOpenCover U V)).inv) =
      ((singularChainComplexFunctor.{u} C).obj R).map ιV ≫ twoOpenCoverChainInr U V R :=
    (congrArg (((singularChainComplexFunctor.{u} C).obj R).map) (Category.assoc _ _ _)).trans
      (CategoryTheory.Functor.map_comp _ _ _)
  exact (congrArg (· ≫ (twoOpenCoverChainComplexZeroIso U V R).hom) h1).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (twoOpenCoverChainInr_comp_zeroIso_hom U V R)).trans
        (congrArg (· ≫ biprod.inr) (TauCeti.singularChainComplexFunctor_obj_map R ιV))))

private lemma map_comp_d_one_zero_comp_zeroIso_hom
    (φ : TopCat.of ↥((U : Set X) ∩ (V : Set X)) ⟶
      (TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.obj (op ⦋1⦌))
    [HasBinaryBiproducts C] :
    (((singularChainComplexFunctor.{u} C).obj R).map φ ≫
        (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).d 1 0) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      (((singularChainComplexFunctor.{u} C).obj R).map φ ≫
          ((singularChainComplexFunctor.{u} C).obj R).map
            ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 0)) ≫
          (twoOpenCoverChainComplexZeroIso U V R).hom -
        (((singularChainComplexFunctor.{u} C).obj R).map φ ≫
          ((singularChainComplexFunctor.{u} C).obj R).map
            ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 1)) ≫
          (twoOpenCoverChainComplexZeroIso U V R).hom :=
  (congrArg (· ≫ (twoOpenCoverChainComplexZeroIso U V R).hom)
    ((congrArg (((singularChainComplexFunctor.{u} C).obj R).map φ ≫ ·)
      (openCoverSingularBicomplex_d_one_zero U V R)).trans (Preadditive.comp_sub _ _ _))).trans
    (Preadditive.sub_comp _ _ _)

omit [HasCoproducts.{u} C] in
private lemma sub_biprod_eq_lift {A B₁ B₂ : ChainComplex C ℕ} [HasBinaryBiproducts C]
    (f : A ⟶ B₁) (g : A ⟶ B₂) : f ≫ biprod.inl - g ≫ biprod.inr = biprod.lift f (-g) := by
  apply biprod.hom_ext <;> simp

omit [HasCoproducts.{u} C] in
private lemma sub_biprod_swap_eq_neg_lift {A B₁ B₂ : ChainComplex C ℕ} [HasBinaryBiproducts C]
    (f : A ⟶ B₁) (g : A ⟶ B₂) : g ≫ biprod.inr - f ≫ biprod.inl = -biprod.lift f (-g) := by
  apply biprod.hom_ext <;> simp

theorem twoOpenCoverInterChainToColumnZero_comp_zeroIso_hom [HasBinaryBiproducts C] :
    twoOpenCoverInterChainToColumnZero U V R ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      biprod.lift
        (SSet.chainComplexMap
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := (V : Set X))))))
          R)
        (-SSet.chainComplexMap
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := (U : Set X))))))
          R) := by
  let ιU := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_left (s := (U : Set X)) (t := (V : Set X))))
  let ιV := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_right (s := (U : Set X)) (t := (V : Set X))))
  have hδ₀ : (((singularChainComplexFunctor.{u} C).obj R).map (twoOpenCoverInterToNerveOne U V) ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 0)) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      SSet.chainComplexMap (TopCat.toSSet.map ιU) R ≫ biprod.inl := by
    rw [chainMap_δ_comp_zeroIso_hom, twoOpenCoverInterToNerveOne_comp_δ_zero,
      map_inl_comp_zeroIso_hom]
  have hδ₁ : (((singularChainComplexFunctor.{u} C).obj R).map (twoOpenCoverInterToNerveOne U V) ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 1)) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      SSet.chainComplexMap (TopCat.toSSet.map ιV) R ≫ biprod.inr := by
    rw [chainMap_δ_comp_zeroIso_hom, twoOpenCoverInterToNerveOne_comp_δ_one,
      map_inr_comp_zeroIso_hom]
  refine (congrArg (· ≫ (twoOpenCoverChainComplexZeroIso U V R).hom)
    (twoOpenCoverInterChainToColumnZero_def U V R)).trans ?_
  refine (map_comp_d_one_zero_comp_zeroIso_hom U V R (twoOpenCoverInterToNerveOne U V)).trans ?_
  exact (congrArg₂ (· - ·) hδ₀ hδ₁).trans (sub_biprod_eq_lift _ _)

private lemma twoOpenCoverInterSwapChain_comp_zeroIso_hom [HasBinaryBiproducts C] :
    (((singularChainComplexFunctor.{u} C).obj R).map
          (twoOpenCoverInterSwapToNerveOne U V) ≫
        (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).d 1 0) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      -(biprod.lift
        (SSet.chainComplexMap
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := (V : Set X))))))
          R)
        (-SSet.chainComplexMap
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := (U : Set X))))))
          R)) := by
  let ιU := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_left (s := (U : Set X)) (t := (V : Set X))))
  let ιV := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_right (s := (U : Set X)) (t := (V : Set X))))
  have hc₀ : (((singularChainComplexFunctor.{u} C).obj R).map
          (twoOpenCoverInterSwapToNerveOne U V) ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 0)) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      SSet.chainComplexMap (TopCat.toSSet.map ιV) R ≫ biprod.inr := by
    rw [chainMap_δ_comp_zeroIso_hom, twoOpenCoverInterSwapToNerveOne_comp_δ_zero,
      map_inr_comp_zeroIso_hom]
  have hc₁ : (((singularChainComplexFunctor.{u} C).obj R).map
          (twoOpenCoverInterSwapToNerveOne U V) ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          ((TauCeti.TopCat.openCoverArrow (twoOpenCover U V)).cechNerve.δ 1)) ≫
        (twoOpenCoverChainComplexZeroIso U V R).hom =
      SSet.chainComplexMap (TopCat.toSSet.map ιU) R ≫ biprod.inl := by
    rw [chainMap_δ_comp_zeroIso_hom, twoOpenCoverInterSwapToNerveOne_comp_δ_one,
      map_inl_comp_zeroIso_hom]
  exact (map_comp_d_one_zero_comp_zeroIso_hom U V R (twoOpenCoverInterSwapToNerveOne U V)).trans
    ((congrArg₂ (· - ·) hc₀ hc₁).trans (sub_biprod_swap_eq_neg_lift _ _))

end ChainDiffPreadditive

section ChainDiffAbelian

variable {X : TopCat.{u}} (U V : Opens X)
  {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

private lemma twoOpenCover_mvIso_hom_eq (q : ℕ) :
    (twoOpenCover_singularBicomplex_mvIso U V R q).hom =
      HomologicalComplex.homologyMap (twoOpenCoverChainComplexZeroIso U V R).hom q ≫
        (HomologicalComplex.homologyBiprodIso
          ((TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).chainComplex R)
          ((TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).chainComplex R) q).hom := by
  rw [twoOpenCover_singularBicomplex_mvIso_def]
  rfl

@[reassoc (attr := simp)]
theorem homologyMap_twoOpenCoverInter_comp_mvIso_hom (q : ℕ) :
    HomologicalComplex.homologyMap (twoOpenCoverInterChainToColumnZero U V R) q ≫
        (twoOpenCover_singularBicomplex_mvIso U V R q).hom =
      SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := (V : Set X))))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := (U : Set X))))))
        q := by
  let ιU := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_left (s := (U : Set X)) (t := (V : Set X))))
  let ιV := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_right (s := (U : Set X)) (t := (V : Set X))))
  have h1 : HomologicalComplex.homologyMap (twoOpenCoverInterChainToColumnZero U V R) q ≫
        (twoOpenCover_singularBicomplex_mvIso U V R q).hom =
      biprod.lift (HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map ιU) R) q)
        (-HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map ιV) R) q) := by
    rw [twoOpenCover_mvIso_hom_eq, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
      twoOpenCoverInterChainToColumnZero_comp_zeroIso_hom,
      HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom,
      HomologicalComplex.homologyMap_neg]
  refine h1.trans ?_
  apply biprod.hom_ext
  · rw [biprod.lift_fst, SSet.mayerVietorisToBiprod_fst]
  · rw [biprod.lift_snd, SSet.mayerVietorisToBiprod_snd]

@[reassoc]
theorem homologyMap_twoOpenCoverInterSwap_comp_mvIso_hom (q : ℕ) :
    HomologicalComplex.homologyMap
          (((singularChainComplexFunctor.{u} C).obj R).map
              (twoOpenCoverInterSwapToNerveOne U V) ≫
            (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).d 1 0) q ≫
        (twoOpenCover_singularBicomplex_mvIso U V R q).hom =
      -SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := (V : Set X))))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := (U : Set X))))))
        q := by
  let ιU := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_left (s := (U : Set X)) (t := (V : Set X))))
  let ιV := TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_right (s := (U : Set X)) (t := (V : Set X))))
  have h1 : HomologicalComplex.homologyMap
          (((singularChainComplexFunctor.{u} C).obj R).map
              (twoOpenCoverInterSwapToNerveOne U V) ≫
            (TauCeti.TopCat.openCoverSingularBicomplex (twoOpenCover U V) R).d 1 0) q ≫
        (twoOpenCover_singularBicomplex_mvIso U V R q).hom =
      -biprod.lift
        (HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map ιU) R) q)
        (-HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map ιV) R) q) := by
    rw [twoOpenCover_mvIso_hom_eq]
    have hcomp := congrArg (fun f ↦ HomologicalComplex.homologyMap f q ≫
        (HomologicalComplex.homologyBiprodIso
          ((TopCat.toSSet.obj (TopCat.of ↥(U : Set X))).chainComplex R)
          ((TopCat.toSSet.obj (TopCat.of ↥(V : Set X))).chainComplex R) q).hom)
      (twoOpenCoverInterSwapChain_comp_zeroIso_hom U V R)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp _ _ q).symm).trans ?_
    refine hcomp.trans ((congrArg (· ≫ _) (HomologicalComplex.homologyMap_neg _ q)).trans ?_)
    refine (Preadditive.neg_comp _ _).trans (congrArg (-·) ?_)
    exact (HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom
        (f₁ := SSet.chainComplexMap (TopCat.toSSet.map ιU) R)
        (f₂ := -SSet.chainComplexMap (TopCat.toSSet.map ιV) R) q).trans
      (congrArg (biprod.lift _) (HomologicalComplex.homologyMap_neg _ q))
  refine h1.trans ?_
  apply biprod.hom_ext
  · rw [Preadditive.neg_comp, Preadditive.neg_comp, biprod.lift_fst,
      SSet.mayerVietorisToBiprod_fst]
  · rw [Preadditive.neg_comp, Preadditive.neg_comp, biprod.lift_snd,
      SSet.mayerVietorisToBiprod_snd]

end ChainDiffAbelian

end NerveOneInter

section AugmentationExactness

variable {X : TopCat.{u}} {U V : Opens X}
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C)

@[reassoc]
theorem homologyMap_openCoverSingularAugmentation_comp_mayerVietorisδ
    (hcov : IsOpenCover (twoOpenCover U V)) (q m : ℕ) (h : m + 1 = q := by lia) :
    HomologicalComplex.homologyMap
          ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0) q ≫
        TopCat.mayerVietorisδ R U.isOpen V.isOpen ((isOpenCover_twoOpenCover_iff U V).1 hcov)
          q m h = 0 := by
  have h1 := congrArg (· ≫ TopCat.mayerVietorisδ R U.isOpen V.isOpen
      ((isOpenCover_twoOpenCover_iff U V).1 hcov) q m h)
    (twoOpenCover_singularBicomplex_mvIso_hom_comp_mayerVietorisFromBiprod U V R q)
  rw [Category.assoc,
    TopCat.mayerVietorisFromBiprod_δ R U.isOpen V.isOpen
      ((isOpenCover_twoOpenCover_iff U V).1 hcov) q m h,
    comp_zero] at h1
  exact h1.symm

@[reassoc]
theorem homologyMap_twoOpenCoverInter_comp_aug (q : ℕ) :
    HomologicalComplex.homologyMap (twoOpenCoverInterChainToColumnZero U V R) q ≫
        HomologicalComplex.homologyMap
          ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0) q = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, twoOpenCoverInterChainToColumnZero_comp_aug,
    HomologicalComplex.homologyMap_zero]

/-- Exactness of the degree-`0` Čech augmentation against the Mayer--Vietoris connecting
morphism at `H_q(X)`. -/
theorem twoOpenCover_singularAugmentation_exactAtSpace
    (hcov : IsOpenCover (twoOpenCover U V)) (q m : ℕ) (h : m + 1 = q := by lia) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap
        ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0) q)
      (TopCat.mayerVietorisδ R U.isOpen V.isOpen ((isOpenCover_twoOpenCover_iff U V).1 hcov) q m h)
      (homologyMap_openCoverSingularAugmentation_comp_mayerVietorisδ R hcov q m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (TopCat.mayerVietoris_exact₃ R U.isOpen V.isOpen
      ((isOpenCover_twoOpenCover_iff U V).1 hcov) q m h)
  refine ShortComplex.isoMk (twoOpenCover_singularBicomplex_mvIso U V R q).symm
    (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (twoOpenCover_singularBicomplex_mvIso_inv_comp_aug U V R q).trans
      (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Exactness of the Čech degree-`1`-to-`0` intersection differential and the degree-`0` Čech
augmentation at `H_q(X₀)`. -/
theorem twoOpenCover_singularAugmentation_exactAtColumnZero
    (hcov : IsOpenCover (twoOpenCover U V)) (q : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (twoOpenCoverInterChainToColumnZero U V R) q)
      (HomologicalComplex.homologyMap
        ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0) q)
      (homologyMap_twoOpenCoverInter_comp_aug R q)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (TopCat.mayerVietoris_exact₂ R U.isOpen V.isOpen
      ((isOpenCover_twoOpenCover_iff U V).1 hcov) q)
  refine ShortComplex.isoMk (Iso.refl _)
    (twoOpenCover_singularBicomplex_mvIso U V R q).symm (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans
      ((Iso.eq_comp_inv (twoOpenCover_singularBicomplex_mvIso U V R q)).2
        (homologyMap_twoOpenCoverInter_comp_mvIso_hom U V R q))
  · exact (twoOpenCover_singularBicomplex_mvIso_inv_comp_aug U V R q).trans
      (Category.comp_id _).symm

/-- Exactness of the Mayer--Vietoris connecting morphism and the Čech degree-`1`-to-`0`
intersection differential at `H_m(U ∩ V)`. -/
theorem twoOpenCover_singularAugmentation_exactAtInter
    (hcov : IsOpenCover (twoOpenCover U V)) (q m : ℕ) (h : m + 1 = q := by lia) :
    (ShortComplex.mk
      (TopCat.mayerVietorisδ R U.isOpen V.isOpen ((isOpenCover_twoOpenCover_iff U V).1 hcov) q m h)
      (HomologicalComplex.homologyMap (twoOpenCoverInterChainToColumnZero U V R) m)
      (by
        rw [← cancel_mono (twoOpenCover_singularBicomplex_mvIso U V R m).hom, Category.assoc,
          homologyMap_twoOpenCoverInter_comp_mvIso_hom, zero_comp]
        exact TopCat.mayerVietorisδ_toBiprod R U.isOpen V.isOpen
          ((isOpenCover_twoOpenCover_iff U V).1 hcov) q m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (TopCat.mayerVietoris_exact₁ R U.isOpen V.isOpen
      ((isOpenCover_twoOpenCover_iff U V).1 hcov) q m h)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (twoOpenCover_singularBicomplex_mvIso U V R m).symm ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans
      ((Iso.eq_comp_inv (twoOpenCover_singularBicomplex_mvIso U V R m)).2
        (homologyMap_twoOpenCoverInter_comp_mvIso_hom U V R m))

/-- For an open cover `twoOpenCover U V`, the degree-`0` Čech augmentation induces an
epimorphism on `H_0`. -/
theorem epi_openCoverSingularAugmentation_homology_zero
    (hcov : IsOpenCover (twoOpenCover U V)) :
    Epi (HomologicalComplex.homologyMap
      ((TauCeti.TopCat.openCoverSingularAugmentation (twoOpenCover U V) R).f 0) 0) := by
  have hepi : Epi (SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))) 0) :=
    TopCat.epi_mayerVietorisFromBiprod_zero R ((isOpenCover_twoOpenCover_iff U V).1 hcov)
  have hepi' : Epi ((twoOpenCover_singularBicomplex_mvIso U V R 0).hom ≫
      SSet.mayerVietorisFromBiprod R
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X))))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))) 0) :=
    epi_comp _ _
  rwa [twoOpenCover_singularBicomplex_mvIso_hom_comp_mayerVietorisFromBiprod] at hepi'

end AugmentationExactness

section FunctorialityAndNaturality

variable {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- Refinement map on Čech--singular bicomplexes induced by a refinement `hr : ∀ i, U i ≤ V (r i)`
over the same ambient space `X`. -/
def openCoverRefinementBicomplexMap {X : TopCat.{u}} {ι κ : Type u}
    (U : ι → Opens X) (V : κ → Opens X) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    TauCeti.TopCat.openCoverSingularBicomplex U R ⟶
      TauCeti.TopCat.openCoverSingularBicomplex V R :=
  TauCeti.TopCat.openCoverSingularBicomplexMap U R V (𝟙 X) r
    (fun i ↦ show Set.MapsTo (𝟙 X) (U i) (V (r i)) from fun _ hx ↦ hr i hx)

/-- Definitional unfolding of `openCoverRefinementBicomplexMap`. -/
theorem openCoverRefinementBicomplexMap_def {X : TopCat.{u}} {ι κ : Type u}
    (U : ι → Opens X) (V : κ → Opens X) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    openCoverRefinementBicomplexMap R U V r hr =
      TauCeti.TopCat.openCoverSingularBicomplexMap U R V (𝟙 X) r (fun i _ hx ↦ hr i hx) := by rfl

/-- The identity refinement induces the identity bicomplex map. -/
@[simp] theorem openCoverRefinementBicomplexMap_id {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X) :
    openCoverRefinementBicomplexMap R U U id (fun _ ↦ le_rfl) = 𝟙 _ :=
  TauCeti.TopCat.openCoverSingularBicomplexMap_id U R

/-- Composition of open-cover refinements induces composition of bicomplex maps. -/
theorem openCoverRefinementBicomplexMap_comp {X : TopCat.{u}} {ι κ τ : Type u}
    (U : ι → Opens X) (V : κ → Opens X) (W : τ → Opens X) (r : ι → κ) (s : κ → τ)
    (hr : ∀ i, U i ≤ V (r i)) (hs : ∀ j, V j ≤ W (s j)) :
    openCoverRefinementBicomplexMap R U W (s ∘ r) (fun i ↦ (hr i).trans (hs (r i))) =
      openCoverRefinementBicomplexMap R U V r hr ≫
        openCoverRefinementBicomplexMap R V W s hs := by
  dsimp only [openCoverRefinementBicomplexMap]
  simpa using TauCeti.TopCat.openCoverSingularBicomplexMap_comp
    U R V W (𝟙 X) (𝟙 X) r s (fun i _ hx ↦ hr i hx) (fun j _ hx ↦ hs j hx)

/-- Full functoriality (identity, general composition, and open-cover refinement specialization)
for `TauCeti.TopCat.openCoverSingularBicomplexMap`. -/
theorem openCoverSingularBicomplexMap_functorial :
    (∀ {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X),
      TauCeti.TopCat.openCoverSingularBicomplexMap U R U (𝟙 X) id (fun _ _ hx ↦ hx) = 𝟙 _) ∧
    (∀ {X Y Z : TopCat.{u}} {ι κ τ : Type u}
      (U : ι → Opens X) (V : κ → Opens Y) (W : τ → Opens Z)
      (f : X ⟶ Y) (g : Y ⟶ Z) (r : ι → κ) (s : κ → τ)
      (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))
      (hg : ∀ j, Set.MapsTo g (V j) (W (s j))),
      TauCeti.TopCat.openCoverSingularBicomplexMap U R W (f ≫ g) (s ∘ r)
          (fun i _ hx ↦ hg (r i) (hf i hx)) =
        TauCeti.TopCat.openCoverSingularBicomplexMap U R V f r hf ≫
          TauCeti.TopCat.openCoverSingularBicomplexMap V R W g s hg) ∧
    (∀ {X : TopCat.{u}} {ι κ τ : Type u}
      (U : ι → Opens X) (V : κ → Opens X) (W : τ → Opens X)
      (r : ι → κ) (s : κ → τ) (hr : ∀ i, U i ≤ V (r i)) (hs : ∀ j, V j ≤ W (s j)),
      TauCeti.TopCat.openCoverSingularBicomplexMap U R W (𝟙 X) (s ∘ r)
          (fun i _ hx ↦ hs (r i) (hr i hx)) =
        TauCeti.TopCat.openCoverSingularBicomplexMap U R V (𝟙 X) r (fun i _ hx ↦ hr i hx) ≫
          TauCeti.TopCat.openCoverSingularBicomplexMap V R W (𝟙 X) s (fun j _ hx ↦ hs j hx)) :=
  ⟨fun U ↦ TauCeti.TopCat.openCoverSingularBicomplexMap_id U R,
   fun U V W f g r s hf hg ↦
     TauCeti.TopCat.openCoverSingularBicomplexMap_comp U R V W f g r s hf hg,
   fun U V W r s hr hs ↦ openCoverRefinementBicomplexMap_comp R U V W r s hr hs⟩

/-- Refinement map on total Čech--singular complexes induced by `hr : ∀ i, U i ≤ V (r i)`. -/
def openCoverRefinementTotalMap [HasCoproducts.{0} C] {X : TopCat.{u}} {ι κ : Type u}
    (U : ι → Opens X) (V : κ → Opens X) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    TauCeti.TopCat.openCoverSingularTotal U R ⟶
      TauCeti.TopCat.openCoverSingularTotal V R :=
  TauCeti.TopCat.openCoverSingularTotalMap U R V (𝟙 X) r
    (fun i ↦ show Set.MapsTo (𝟙 X) (U i) (V (r i)) from fun _ hx ↦ hr i hx)

/-- Definitional unfolding of `openCoverRefinementTotalMap`. -/
theorem openCoverRefinementTotalMap_def [HasCoproducts.{0} C] {X : TopCat.{u}} {ι κ : Type u}
    (U : ι → Opens X) (V : κ → Opens X) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    openCoverRefinementTotalMap R U V r hr =
      TauCeti.TopCat.openCoverSingularTotalMap U R V (𝟙 X) r (fun i _ hx ↦ hr i hx) := by rfl

@[simp] theorem openCoverRefinementTotalMap_id [HasCoproducts.{0} C] {X : TopCat.{u}}
    {ι : Type u} (U : ι → Opens X) :
    openCoverRefinementTotalMap R U U id (fun _ ↦ le_rfl) = 𝟙 _ :=
  TauCeti.TopCat.openCoverSingularTotalMap_id U R

theorem openCoverRefinementTotalMap_comp [HasCoproducts.{0} C] {X : TopCat.{u}} {ι κ τ : Type u}
    (U : ι → Opens X) (V : κ → Opens X) (W : τ → Opens X) (r : ι → κ) (s : κ → τ)
    (hr : ∀ i, U i ≤ V (r i)) (hs : ∀ j, V j ≤ W (s j)) :
    openCoverRefinementTotalMap R U W (s ∘ r) (fun i ↦ (hr i).trans (hs (r i))) =
      openCoverRefinementTotalMap R U V r hr ≫
        openCoverRefinementTotalMap R V W s hs := by
  dsimp only [openCoverRefinementTotalMap]
  simpa using TauCeti.TopCat.openCoverSingularTotalMap_comp
    U R V W (𝟙 X) (𝟙 X) r s (fun i _ hx ↦ hr i hx) (fun j _ hx ↦ hs j hx)

private lemma openCoverSingularBicomplexMap_f_zero_eq
    {X Y : TopCat.{u}} {ι κ : Type u} (U : ι → Opens X) (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    (TauCeti.TopCat.openCoverSingularBicomplexMap U R V f r hf).f 0 =
      ((singularChainComplexFunctor.{u} C).obj R).map
        ((Arrow.mapCechNerve (TauCeti.TopCat.openCoverArrowMap U V f r hf)).app (op ⦋0⦌)) := by
  ext q; exact TauCeti.TopCat.openCoverSingularBicomplexMap_f U R V f r hf 0 q

/-- Naturality of `TauCeti.TopCat.openCoverSingularAugmentation` under maps of covered spaces. -/
@[reassoc]
theorem openCoverSingularBicomplexMap_comp_augmentation [HasZeroObject C]
    {X Y : TopCat.{u}} {ι κ : Type u} (U : ι → Opens X) (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    TauCeti.TopCat.openCoverSingularBicomplexMap U R V f r hf ≫
        TauCeti.TopCat.openCoverSingularAugmentation V R =
      TauCeti.TopCat.openCoverSingularAugmentation U R ≫
        (ChainComplex.single₀ (ChainComplex C ℕ)).map
          (((singularChainComplexFunctor.{u} C).obj R).map f) := by
  apply HomologicalComplex.to_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    TauCeti.TopCat.openCoverSingularAugmentation_f_zero,
    TauCeti.TopCat.openCoverSingularAugmentation_f_zero,
    ChainComplex.single₀_map_f_zero, openCoverSingularBicomplexMap_f_zero_eq]
  have hw :
      (Arrow.mapCechNerve (TauCeti.TopCat.openCoverArrowMap U V f r hf)).app (op ⦋0⦌) ≫
          WidePullback.base _ = WidePullback.base _ ≫ f := by
    simp
  have hmap := congrArg (((singularChainComplexFunctor.{u} C).obj R).map) hw
  change ((singularChainComplexFunctor.{u} C).obj R).map _ ≫
      ((singularChainComplexFunctor.{u} C).obj R).map (WidePullback.base _) =
    ((singularChainComplexFunctor.{u} C).obj R).map (WidePullback.base _) ≫
      ((singularChainComplexFunctor.{u} C).obj R).map f
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact hmap

/-- Naturality of `TauCeti.TopCat.openCoverSingularAugmentation` under open-cover refinements
over a fixed space `X`. -/
@[reassoc (attr := simp)]
theorem openCoverRefinementBicomplexMap_comp_augmentation [HasZeroObject C]
    {X : TopCat.{u}} {ι κ : Type u} (U : ι → Opens X) (V : κ → Opens X)
    (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    openCoverRefinementBicomplexMap R U V r hr ≫
        TauCeti.TopCat.openCoverSingularAugmentation V R =
      TauCeti.TopCat.openCoverSingularAugmentation U R := by
  rw [openCoverRefinementBicomplexMap, openCoverSingularBicomplexMap_comp_augmentation,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]

private lemma openCoverCechNerveZeroIso_inv_comp_mapCechNerve_zero
    {X Y : TopCat.{u}} {ι κ : Type u} (U : ι → Opens X) (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    (openCoverCechNerveZeroIso U).inv ≫
        (Arrow.mapCechNerve (TauCeti.TopCat.openCoverArrowMap U V f r hf)).app (op ⦋0⦌) =
      (TauCeti.TopCat.openCoverArrowMap U V f r hf).left ≫
        (openCoverCechNerveZeroIso V).inv := by
  let F := TauCeti.TopCat.openCoverArrowMap U V f r hf
  apply WidePullback.hom_ext
  · intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    have hπ : (Arrow.mapCechNerve F).app (op ⦋0⦌) ≫
        WidePullback.π (fun _ ↦ (TauCeti.TopCat.openCoverArrow V).hom) 0 =
        WidePullback.π (fun _ ↦ (TauCeti.TopCat.openCoverArrow U).hom) 0 ≫ F.left := by
      rw [Arrow.mapCechNerve_app, WidePullback.lift_π]
    have hw1 := (Category.assoc _ _ _).trans ((congrArg ((openCoverCechNerveZeroIso U).inv ≫ ·)
      hπ).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.left)
        (openCoverCechNerveZeroIso_inv_comp_pi_zero U)).trans (Category.id_comp _))))
    have hw2 := (Category.assoc _ _ _).trans ((congrArg (F.left ≫ ·)
      (openCoverCechNerveZeroIso_inv_comp_pi_zero V)).trans (Category.comp_id _))
    exact hw1.trans hw2.symm
  · have hbase : (Arrow.mapCechNerve F).app (op ⦋0⦌) ≫
        WidePullback.base (fun _ ↦ (TauCeti.TopCat.openCoverArrow V).hom) =
        WidePullback.base (fun _ ↦ (TauCeti.TopCat.openCoverArrow U).hom) ≫ F.right := by
      rw [Arrow.mapCechNerve_app, WidePullback.lift_base]
    have hb1 : ((openCoverCechNerveZeroIso U).inv ≫ (Arrow.mapCechNerve F).app (op ⦋0⦌)) ≫
        WidePullback.base (fun _ ↦ (TauCeti.TopCat.openCoverArrow V).hom) =
        TauCeti.TopCat.openCoverMap U ≫ f := by
      refine (Category.assoc _ _ _).trans ((congrArg _ hbase).trans
        ((Category.assoc _ _ _).symm.trans ?_))
      refine (congrArg (· ≫ F.right) (openCoverCechNerveZeroIso_inv_comp_aug U)).trans ?_
      rw [TauCeti.TopCat.openCoverArrowMap_right]
    have hb2 := (Category.assoc _ _ _).trans
      (congrArg (F.left ≫ ·) (openCoverCechNerveZeroIso_inv_comp_aug V))
    have hw := F.w
    rw [TauCeti.TopCat.openCoverArrowMap_right] at hw
    exact hb1.trans (hw.symm.trans hb2.symm)

private lemma twoOpenCover_naturality_branch [HasBinaryBiproducts C]
    {X Y : TopCat.{u}} {U₁ V₁ : Opens X} {U₂ V₂ : Opens Y} {A₁ A₂ : TopCat.{u}} (f : X ⟶ Y)
    (hf : ∀ i : ULift.{u} (Fin 2), Set.MapsTo f (twoOpenCover U₁ V₁ i) (twoOpenCover U₂ V₂ (id i)))
    (i₁ : A₁ ⟶ TopCat.of (Σ i, twoOpenCover U₁ V₁ i))
    (i₂ : A₂ ⟶ TopCat.of (Σ i, twoOpenCover U₂ V₂ i)) (g : A₁ ⟶ A₂)
    (hleft : i₁ ≫ (TauCeti.TopCat.openCoverArrowMap (twoOpenCover U₁ V₁)
      (twoOpenCover U₂ V₂) f id hf).left = g ≫ i₂)
    {j₁ : ((singularChainComplexFunctor.{u} C).obj R).obj A₁ ⟶
      (TopCat.toSSet.obj (TopCat.of ↥(U₁ : Set X))).chainComplex R ⊞
        (TopCat.toSSet.obj (TopCat.of ↥(V₁ : Set X))).chainComplex R}
    {j₂ : ((singularChainComplexFunctor.{u} C).obj R).obj A₂ ⟶
      (TopCat.toSSet.obj (TopCat.of ↥(U₂ : Set Y))).chainComplex R ⊞
        (TopCat.toSSet.obj (TopCat.of ↥(V₂ : Set Y))).chainComplex R}
    (h₁ : ((singularChainComplexFunctor.{u} C).obj R).map
        (i₁ ≫ (openCoverCechNerveZeroIso (twoOpenCover U₁ V₁)).inv) ≫
        (twoOpenCoverChainComplexZeroIso U₁ V₁ R).hom = j₁)
    (h₂ : ((singularChainComplexFunctor.{u} C).obj R).map
        (i₂ ≫ (openCoverCechNerveZeroIso (twoOpenCover U₂ V₂)).inv) ≫
        (twoOpenCoverChainComplexZeroIso U₂ V₂ R).hom = j₂)
    {m : (TopCat.toSSet.obj (TopCat.of ↥(U₁ : Set X))).chainComplex R ⊞
        (TopCat.toSSet.obj (TopCat.of ↥(V₁ : Set X))).chainComplex R ⟶
      (TopCat.toSSet.obj (TopCat.of ↥(U₂ : Set Y))).chainComplex R ⊞
        (TopCat.toSSet.obj (TopCat.of ↥(V₂ : Set Y))).chainComplex R}
    (hm : SSet.chainComplexMap (TopCat.toSSet.map g) R ≫ j₂ = j₁ ≫ m) :
    ((singularChainComplexFunctor.{u} C).obj R).map
        (i₁ ≫ (openCoverCechNerveZeroIso (twoOpenCover U₁ V₁)).inv) ≫
        (TauCeti.TopCat.openCoverSingularBicomplexMap (twoOpenCover U₁ V₁) R
          (twoOpenCover U₂ V₂) f id hf).f 0 ≫
        (twoOpenCoverChainComplexZeroIso U₂ V₂ R).hom =
      (((singularChainComplexFunctor.{u} C).obj R).map
        (i₁ ≫ (openCoverCechNerveZeroIso (twoOpenCover U₁ V₁)).inv) ≫
        (twoOpenCoverChainComplexZeroIso U₁ V₁ R).hom) ≫ m := by
  have hcomp : i₁ ≫ ((openCoverCechNerveZeroIso (twoOpenCover U₁ V₁)).inv ≫
        (Arrow.mapCechNerve (TauCeti.TopCat.openCoverArrowMap (twoOpenCover U₁ V₁)
          (twoOpenCover U₂ V₂) f id hf)).app (op ⦋0⦌)) =
      g ≫ (i₂ ≫ (openCoverCechNerveZeroIso (twoOpenCover U₂ V₂)).inv) := by
    rw [openCoverCechNerveZeroIso_inv_comp_mapCechNerve_zero, ← Category.assoc, hleft,
      Category.assoc]
  have hmap : ((singularChainComplexFunctor.{u} C).obj R).map
        (i₁ ≫ (openCoverCechNerveZeroIso (twoOpenCover U₁ V₁)).inv) ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          ((Arrow.mapCechNerve (TauCeti.TopCat.openCoverArrowMap (twoOpenCover U₁ V₁)
            (twoOpenCover U₂ V₂) f id hf)).app (op ⦋0⦌)) =
      ((singularChainComplexFunctor.{u} C).obj R).map g ≫
        ((singularChainComplexFunctor.{u} C).obj R).map
          (i₂ ≫ (openCoverCechNerveZeroIso (twoOpenCover U₂ V₂)).inv) :=
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _
      ((Category.assoc _ _ _).trans hcomp))).trans (CategoryTheory.Functor.map_comp _ _ _)
  have h0 := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (twoOpenCoverChainComplexZeroIso U₂ V₂ R).hom)
      ((congrArg (_ ≫ ·) (openCoverSingularBicomplexMap_f_zero_eq R _ _ f id hf)).trans hmap))
  refine h0.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_))
  exact (congrArg (· ≫ j₂) (TauCeti.singularChainComplexFunctor_obj_map R g)).trans
    (hm.trans (congrArg (· ≫ m) h₁.symm))

/-- Naturality of `twoOpenCoverChainComplexZeroIso` under a map `f : X ⟶ Y` sending `U₁` to
`U₂` and `V₁` to `V₂`. -/
@[reassoc]
theorem twoOpenCoverChainComplexZeroIso_naturality [HasBinaryBiproducts C]
    {X Y : TopCat.{u}} {U₁ V₁ : Opens X} {U₂ V₂ : Opens Y} (f : X ⟶ Y)
    (hfU : Set.MapsTo f (U₁ : Set X) (U₂ : Set Y))
    (hfV : Set.MapsTo f (V₁ : Set X) (V₂ : Set Y)) :
    (TauCeti.TopCat.openCoverSingularBicomplexMap (twoOpenCover U₁ V₁) R
          (twoOpenCover U₂ V₂) f id
          (by
            intro ⟨i⟩
            fin_cases i
            · exact hfU
            · exact hfV)).f 0 ≫
        (twoOpenCoverChainComplexZeroIso U₂ V₂ R).hom =
      (twoOpenCoverChainComplexZeroIso U₁ V₁ R).hom ≫
        biprod.map
          (SSet.chainComplexMap
            (TopCat.toSSet.map (TopCat.ofHom ⟨hfU.restrict f _ _, f.hom.continuous.restrict hfU⟩))
            R)
          (SSet.chainComplexMap
            (TopCat.toSSet.map (TopCat.ofHom ⟨hfV.restrict f _ _, f.hom.continuous.restrict hfV⟩))
            R) := by
  have hf : ∀ i : ULift.{u} (Fin 2),
      Set.MapsTo f (twoOpenCover U₁ V₁ i) (twoOpenCover U₂ V₂ (id i)) := by
    intro ⟨i⟩
    fin_cases i <;> assumption
  let gU : TopCat.of ↥(U₁ : Set X) ⟶ TopCat.of ↥(U₂ : Set Y) :=
    TopCat.ofHom ⟨hfU.restrict f _ _, f.hom.continuous.restrict hfU⟩
  let gV : TopCat.of ↥(V₁ : Set X) ⟶ TopCat.of ↥(V₂ : Set Y) :=
    TopCat.ofHom ⟨hfV.restrict f _ _, f.hom.continuous.restrict hfV⟩
  apply twoOpenCover_columnZero_hom_ext U₁ V₁ R
  · dsimp only [twoOpenCoverChainInl]
    exact (twoOpenCover_naturality_branch R f hf (twoOpenCoverInl U₁ V₁) (twoOpenCoverInl U₂ V₂)
      gU (ConcreteCategory.hom_ext _ _ fun _ ↦ by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          TauCeti.TopCat.openCoverArrowMap_left_apply]; rfl)
      (twoOpenCoverChainInl_comp_zeroIso_hom U₁ V₁ R)
      (twoOpenCoverChainInl_comp_zeroIso_hom U₂ V₂ R)
      (biprod.inl_map (SSet.chainComplexMap (TopCat.toSSet.map gU) R)
        (SSet.chainComplexMap (TopCat.toSSet.map gV) R)).symm).trans (Category.assoc _ _ _)
  · dsimp only [twoOpenCoverChainInr]
    exact (twoOpenCover_naturality_branch R f hf (twoOpenCoverInr U₁ V₁) (twoOpenCoverInr U₂ V₂)
      gV (ConcreteCategory.hom_ext _ _ fun _ ↦ by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          TauCeti.TopCat.openCoverArrowMap_left_apply]; rfl)
      (twoOpenCoverChainInr_comp_zeroIso_hom U₁ V₁ R)
      (twoOpenCoverChainInr_comp_zeroIso_hom U₂ V₂ R)
      (biprod.inr_map (SSet.chainComplexMap (TopCat.toSSet.map gU) R)
        (SSet.chainComplexMap (TopCat.toSSet.map gV) R)).symm).trans (Category.assoc _ _ _)

end FunctorialityAndNaturality

section MVNaturality

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C)

/-- Naturality of `twoOpenCover_singularBicomplex_mvIso` under a map `f : X ⟶ Y` sending `U₁`
to `U₂` and `V₁` to `V₂`. -/
@[reassoc]
theorem twoOpenCover_singularBicomplex_mvIso_naturality
    {X Y : TopCat.{u}} {U₁ V₁ : Opens X} {U₂ V₂ : Opens Y}
    (f : X ⟶ Y) (hfU : Set.MapsTo f (U₁ : Set X) (U₂ : Set Y))
    (hfV : Set.MapsTo f (V₁ : Set X) (V₂ : Set Y)) (q : ℕ) :
    HomologicalComplex.homologyMap
          ((TauCeti.TopCat.openCoverSingularBicomplexMap (twoOpenCover U₁ V₁) R
            (twoOpenCover U₂ V₂) f id
            (by
              intro ⟨i⟩
              fin_cases i
              · exact hfU
              · exact hfV)).f 0) q ≫
        (twoOpenCover_singularBicomplex_mvIso U₂ V₂ R q).hom =
      (twoOpenCover_singularBicomplex_mvIso U₁ V₁ R q).hom ≫
        biprod.map
          (SSet.homologyMap
            (TopCat.toSSet.map (TopCat.ofHom ⟨hfU.restrict f _ _, f.hom.continuous.restrict hfU⟩))
            R q)
          (SSet.homologyMap
            (TopCat.toSSet.map (TopCat.ofHom ⟨hfV.restrict f _ _, f.hom.continuous.restrict hfV⟩))
            R q) := by
  rw [twoOpenCover_mvIso_hom_eq, twoOpenCover_mvIso_hom_eq, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp,
    twoOpenCoverChainComplexZeroIso_naturality R f hfU hfV,
    HomologicalComplex.homologyMap_comp, Category.assoc]
  refine (congrArg (HomologicalComplex.homologyMap (twoOpenCoverChainComplexZeroIso U₁ V₁ R).hom
      q ≫ ·)
    (HomologicalComplex.homologyMap_biprod_map_comp_homologyBiprodIso_hom
      (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom ⟨hfU.restrict f _ _, f.hom.continuous.restrict hfU⟩)) R)
      (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom ⟨hfV.restrict f _ _, f.hom.continuous.restrict hfV⟩)) R)
      q)).trans ?_
  exact (Category.assoc _ _ _).symm

end MVNaturality

section RealWitness

/-- The open ray `{x : ℝ | x < 1}` in `TopCat.of ℝ`. -/
def realOpenLeftInterval : Opens (TopCat.of ℝ) := ⟨Set.Iio (1 : ℝ), isOpen_Iio⟩

/-- The open ray `{x : ℝ | -1 < x}` in `TopCat.of ℝ`. -/
def realOpenRightInterval : Opens (TopCat.of ℝ) := ⟨Set.Ioi (-1 : ℝ), isOpen_Ioi⟩

/-- `twoOpenCover realOpenLeftInterval realOpenRightInterval` covers `ℝ`. -/
theorem isOpenCover_twoOpenCover_realIntervals :
    IsOpenCover (twoOpenCover realOpenLeftInterval realOpenRightInterval) := by
  rw [isOpenCover_twoOpenCover_iff, Set.eq_univ_iff_forall]
  exact fun x ↦ (lt_or_ge x 1).imp id fun hx ↦ by change (-1 : ℝ) < x; linarith

/-- The overlap `{x : ℝ | x < 1} ∩ {x : ℝ | -1 < x}` is nonempty (containing `0`). -/
theorem realIntervals_inter_nonempty :
    ((realOpenLeftInterval : Set ℝ) ∩ (realOpenRightInterval : Set ℝ)).Nonempty :=
  ⟨0, by simp [realOpenLeftInterval, realOpenRightInterval]⟩

/-- Neither `realOpenLeftInterval` nor `realOpenRightInterval` is the whole space `ℝ`. -/
theorem realIntervals_proper :
    (realOpenLeftInterval : Set ℝ) ≠ Set.univ ∧
      (realOpenRightInterval : Set ℝ) ≠ Set.univ :=
  ⟨fun h ↦ by have hmem : (2 : ℝ) ∈ (realOpenLeftInterval : Set ℝ) := h ▸ Set.mem_univ _
              change (2 : ℝ) < 1 at hmem; linarith,
   fun h ↦ by have hmem : (-2 : ℝ) ∈ (realOpenRightInterval : Set ℝ) := h ▸ Set.mem_univ _
              change (-1 : ℝ) < -2 at hmem; linarith⟩

/-- Unconditional non-vacuity witness on `ℝ` with `U = {x | x < 1}` and `V = {x | -1 < x}`:
the open cover satisfies exactness at `H_q(ℝ)` and `H_q(X₀)`, degree-zero augmentation
surjectivity, and biproduct identification via `twoOpenCover_singularBicomplex_mvIso`. -/
theorem realIntervals_cechMV_witness {C : Type v} [Category.{w} C]
    [HasCoproducts.{0} C] [Abelian C] (R : C) (q m : ℕ) (h : m + 1 = q := by lia) :
    ((realOpenLeftInterval : Set ℝ) ∩ (realOpenRightInterval : Set ℝ)).Nonempty ∧
      IsOpenCover (twoOpenCover realOpenLeftInterval realOpenRightInterval) ∧
      (ShortComplex.mk
        (HomologicalComplex.homologyMap
          ((TauCeti.TopCat.openCoverSingularAugmentation
            (twoOpenCover realOpenLeftInterval realOpenRightInterval) R).f 0) q)
        (TopCat.mayerVietorisδ R realOpenLeftInterval.isOpen realOpenRightInterval.isOpen
          ((isOpenCover_twoOpenCover_iff _ _).1 isOpenCover_twoOpenCover_realIntervals) q m h)
        (homologyMap_openCoverSingularAugmentation_comp_mayerVietorisδ R
          isOpenCover_twoOpenCover_realIntervals q m h)).Exact ∧
      (ShortComplex.mk
        (HomologicalComplex.homologyMap
          (twoOpenCoverInterChainToColumnZero realOpenLeftInterval realOpenRightInterval R) q)
        (HomologicalComplex.homologyMap
          ((TauCeti.TopCat.openCoverSingularAugmentation
            (twoOpenCover realOpenLeftInterval realOpenRightInterval) R).f 0) q)
        (homologyMap_twoOpenCoverInter_comp_aug R q)).Exact ∧
      Epi (HomologicalComplex.homologyMap
        ((TauCeti.TopCat.openCoverSingularAugmentation
          (twoOpenCover realOpenLeftInterval realOpenRightInterval) R).f 0) 0) :=
  ⟨realIntervals_inter_nonempty,
   isOpenCover_twoOpenCover_realIntervals,
   twoOpenCover_singularAugmentation_exactAtSpace R isOpenCover_twoOpenCover_realIntervals q m h,
   twoOpenCover_singularAugmentation_exactAtColumnZero R isOpenCover_twoOpenCover_realIntervals q,
   epi_openCoverSingularAugmentation_homology_zero R isOpenCover_twoOpenCover_realIntervals⟩

end RealWitness

end AlgebraicTopology.LocalOrientCechMVInterop
