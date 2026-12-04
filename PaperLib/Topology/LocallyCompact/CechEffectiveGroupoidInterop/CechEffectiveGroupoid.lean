/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.Topology.Category.TopCat.Cech.Refinement
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Effective

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Topology.CategoryTheory.ActionGroupoid.Coarse
import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice
import TauCeti.Topology.CategoryTheory.Groupoid.Constructions

/-!
# Čech Open-Cover Diagrams and Effective Action Groupoids

This module bridges Čech open-cover diagrams (`TauCeti.TopCat.cechOpenDiagram` and
`TauCeti.TopCat.cechRefinement`) with the effective quotient of topological action groupoids
(`TauCeti.ActionGroupoid.Effective` and `TauCeti.ActionGroupoid.toEffective`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Topology.LocallyCompact.toEffectiveStrictInv`: explicit strict inverse functor
  `Effective G X ⥤ ActionCategory G X` when no nontrivial group element fixes a nonempty open set.
* `PaperLib.Topology.LocallyCompact.faithfulActionToEffectiveIso`,
  `PaperLib.Topology.LocallyCompact.faithfulActionToEffectiveEquivalence`: strict isomorphism in
  `CategoryTheory.Cat` and categorical equivalence `ActionCategory G X ≌ Effective G X`.
* `PaperLib.Topology.LocallyCompact.TrivialActionSpace`: wrapper type equipping any topological
  space with the trivial group action.
* `PaperLib.Topology.LocallyCompact.unitsIntMulEquivZMod2`: group isomorphism
  `ℤˣ ≃* Multiplicative (ZMod 2)`.
* `PaperLib.Topology.LocallyCompact.reflectionGroupoidToEffectiveIso`: categorical isomorphism
  `ActionCategory ℤˣ ℝ ≅ Effective ℤˣ ℝ` for the reflection action.
* `PaperLib.Topology.LocallyCompact.puncturedRealSubMulAction`,
  `PaperLib.Topology.LocallyCompact.puncturedRealTopSubMulAction`,
  `PaperLib.Topology.LocallyCompact.puncturedRealCover`: invariant subsets and two-member open
  cover of `ℝ \ {0}`.

## Main results

* `PaperLib.Topology.LocallyCompact.germRel_iff_exists_open_le_cechSingleton`,
  `PaperLib.Topology.LocallyCompact.germRel_iff_forall_cechSingleton_exists_open`,
  `PaperLib.Topology.LocallyCompact.mem_germKernel_iff_exists_open_le_cechSingleton`: Čech
  open-cover characterizations of `TauCeti.ActionGroupoid.germRel` and
  `TauCeti.MulAction.germKernel`.
* `PaperLib.Topology.LocallyCompact.cechRefinement_germRel_compat`,
  `PaperLib.Topology.LocallyCompact.cechRefinement_mem_germKernel_compat`,
  `PaperLib.Topology.LocallyCompact.cechRefinement_germRel_iff`: compatibility of germ locality
  under `TauCeti.TopCat.cechRefinement`.
* `PaperLib.Topology.LocallyCompact.toEffective_kernel_eq_ineffectiveGermRel`,
  `PaperLib.Topology.LocallyCompact.toEffective_kernel_eq_etaleGermRel`,
  `PaperLib.Topology.LocallyCompact.ker_mapAut_toEffective_eq_ineffectiveKernel`,
  `PaperLib.Topology.LocallyCompact.card_ker_mapAut_toEffective_eq_card_germKernel`: functor
  congruence and vertex-group kernel identities for `toEffective`.
* `PaperLib.Topology.LocallyCompact.toEffective_faithful_iff_eq_one_of_fixes_nonempty_open`,
  `PaperLib.Topology.LocallyCompact.toEffective_isEquivalence_iff_eq_one_of_fixes_nonempty_open`,
  `PaperLib.Topology.LocallyCompact.toEffective_faithful_iff_cechOpenCover`,
  `PaperLib.Topology.LocallyCompact.toEffective_isEquivalence_iff_cechOpenCover`: necessary and
  sufficient topological and Čech-cover criteria for `toEffective` to be faithful or an
  equivalence.
* `PaperLib.Topology.LocallyCompact.faithful_toEffective_unitsInt_real`,
  `PaperLib.Topology.LocallyCompact.not_faithful_toEffective_trivialActionSpace_real`,
  `PaperLib.Topology.LocallyCompact.puncturedRealCover_isOpenCover`: separation results
  contrasting the reflection action of `ℤˣ` on `ℝ` against the trivial action on
  `TrivialActionSpace ℝ`, plus trivial stabilizers on the two-member cover of `ℝ \ {0}`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, doi:10.1017/cbo9780511615450.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, doi:10.1007/978-1-4757-3951-0.

## Tags

Čech open cover, action groupoid, effective groupoid, germ kernel, locally compact
-/

public section

open CategoryTheory hiding Quotient
open Filter MulAction Set TopologicalSpace Topology

namespace PaperLib.Topology.LocallyCompact

universe u v w

section CechOpenDiagramAPI

variable {X : TopCat.{v}} {ι : Type u} (U : ι → Opens X)

/-- On a singleton Čech index `CechIndex.singleton i`, the underlying subset of the Čech open
diagram is the cover member `(U i : Set X)`. -/
theorem cechIntersection_singleton_eq_coverSet_simp (i : ι) :
    ((TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) : Set X) =
      (U i : Set X) := by
  simp

/-- Membership in an object of the Čech open diagram means membership in every indexed open set
of the finite subset `s.1`. -/
theorem mem_cechOpenDiagram_obj_iff (x : X) (s : TauCeti.TopCat.CechIndex ι) :
    x ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s ↔ ∀ i ∈ s.1, x ∈ U i := by
  simp

/-- Morphisms in the Čech index category induce reverse inclusions on underlying subsets of
`(cechOpenDiagram U).obj`. -/
theorem cechOpenDiagram_map_subset {s t : TauCeti.TopCat.CechIndex ι} (f : s ⟶ t) :
    ((TauCeti.TopCat.cechOpenDiagram U).obj s : Set X) ⊆
      ((TauCeti.TopCat.cechOpenDiagram U).obj t : Set X) := by
  rw [TauCeti.TopCat.cechOpenDiagram_obj, TauCeti.TopCat.cechOpenDiagram_obj]
  exact TauCeti.TopCat.cechIntersection_mono U f.le

/-- Any object of the Čech open diagram at `s` is contained in each member `U i` for `i ∈ s.1`. -/
theorem cechOpenDiagram_obj_le_coverSet {s : TauCeti.TopCat.CechIndex ι} {i : ι}
    (hi : i ∈ s.1) : (TauCeti.TopCat.cechOpenDiagram U).obj s ≤ U i := by
  intro x hx
  exact (mem_cechOpenDiagram_obj_iff U x s).mp hx i hi

/-- Every point of `X` belongs to a singleton object of the Čech open diagram of an open
cover. -/
theorem cechOpenCover_exists_singleton_mem (hU : IsOpenCover U) (x : X) :
    ∃ i : ι, x ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) := by
  simp only [TauCeti.TopCat.cechOpenDiagram_obj]
  exact TauCeti.TopCat.exists_mem_cechIntersection_singleton U hU x

/-- The supremum of the singleton objects of the Čech open diagram of an open cover is `⊤`. -/
theorem cechOpenDiagram_iSup_singleton_eq_top (hU : IsOpenCover U) :
    ⨆ i : ι, (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) =
      ⊤ := by
  simpa [TauCeti.TopCat.cechOpenDiagram_obj, TauCeti.TopCat.cechIntersection_singleton] using
    hU.iSup_eq_top

/-- The union of the singleton cover sets of the Čech open diagram of an open cover is
`Set.univ`. -/
theorem cechOpenDiagram_iUnion_singleton_eq_univ (hU : IsOpenCover U) :
    (⋃ i : ι,
      ((TauCeti.TopCat.cechOpenDiagram U).obj
        (TauCeti.TopCat.CechIndex.singleton i) : Set X)) = Set.univ := by
  simpa [TauCeti.TopCat.cechOpenDiagram_obj, TauCeti.TopCat.cechIntersection_singleton] using
    hU.iSup_set_eq_univ

/-- The canonical inclusion from `(cechTopDiagram U).obj s` lands in
`(cechOpenDiagram U).obj s`. -/
theorem cechInclusion_mem_cechOpenDiagram (s : TauCeti.TopCat.CechIndex ι)
    (x : (TauCeti.TopCat.cechTopDiagram U).obj s) :
    TauCeti.TopCat.cechInclusion U s x ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s := by
  have hx : TauCeti.TopCat.cechInclusion U s
      (eqToHom (TauCeti.TopCat.cechTopDiagram_obj U s).symm
        (eqToHom (TauCeti.TopCat.cechTopDiagram_obj U s) x)) =
      (eqToHom (TauCeti.TopCat.cechTopDiagram_obj U s) x).1 :=
    TauCeti.TopCat.cechInclusion_apply U s _
  have hcast :
      (eqToHom (TauCeti.TopCat.cechTopDiagram_obj U s).symm
        (eqToHom (TauCeti.TopCat.cechTopDiagram_obj U s) x)) = x := by
    simp only [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, TopCat.hom_id,
      ContinuousMap.id_apply]
  rw [hcast] at hx
  rw [hx, TauCeti.TopCat.cechOpenDiagram_obj]
  exact (eqToHom (TauCeti.TopCat.cechTopDiagram_obj U s) x).2

end CechOpenDiagramAPI

section CechLocality

variable {G : Type*} {X : TopCat.{v}} [Group G] [MulAction G X]
variable {ι : Type u} (U : ι → Opens X)

/-- If two parallel arrows in `ActionCategory G X` act identically on a Čech intersection
`(cechOpenDiagram U).obj s` containing the source point `a.back`, then they are related by
`germRel` and have the same image in `Effective G X`. -/
theorem germRel_of_smul_eq_on_cechIntersection
    (s : TauCeti.TopCat.CechIndex ι) {a b : ActionCategory G X} {f f' : a ⟶ b}
    (ha : a.back ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s)
    (heq : ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s, (f.hom : G) • y = (f'.hom : G) • y) :
    TauCeti.ActionGroupoid.germRel G X f f' ∧
      (TauCeti.ActionGroupoid.toEffective G X).map f =
        (TauCeti.ActionGroupoid.toEffective G X).map f' := by
  have hgerm : TauCeti.ActionGroupoid.germRel G X f f' := by
    rw [TauCeti.ActionGroupoid.germRel_iff]
    filter_upwards [((TauCeti.TopCat.cechOpenDiagram U).obj s).isOpen.mem_nhds ha] with y hy
    exact heq y hy
  exact ⟨hgerm, CategoryTheory.Quotient.sound (TauCeti.ActionGroupoid.germRel G X) hgerm⟩

/-- Specialization of `germRel_of_smul_eq_on_cechIntersection` to singleton Čech indices. -/
theorem germRel_of_smul_eq_on_cechSingleton
    (i : ι) {a b : ActionCategory G X} {f f' : a ⟶ b}
    (ha : a.back ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i))
    (heq : ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i),
      (f.hom : G) • y = (f'.hom : G) • y) :
    TauCeti.ActionGroupoid.germRel G X f f' ∧
      (TauCeti.ActionGroupoid.toEffective G X).map f =
        (TauCeti.ActionGroupoid.toEffective G X).map f' :=
  germRel_of_smul_eq_on_cechIntersection U (TauCeti.TopCat.CechIndex.singleton i) ha heq

/-- If a group element fixes every point of a Čech intersection `(cechOpenDiagram U).obj s`
containing `x`, then it belongs to `germKernel G x`. -/
theorem mem_germKernel_of_fixes_cechIntersection (s : TauCeti.TopCat.CechIndex ι)
    {x : X} (hx : x ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s) {g : G}
    (hfix : ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s, g • y = y) :
    g ∈ TauCeti.MulAction.germKernel G x := by
  rw [TauCeti.MulAction.mem_germKernel]
  filter_upwards [((TauCeti.TopCat.cechOpenDiagram U).obj s).isOpen.mem_nhds hx] with y hy
  exact hfix y hy

/-- Specialization of `mem_germKernel_of_fixes_cechIntersection` to singleton Čech indices. -/
theorem mem_germKernel_of_fixes_cechSingleton (i : ι) {x : X}
    (hx : x ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i))
    {g : G}
    (hfix : ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i),
      g • y = y) :
    g ∈ TauCeti.MulAction.germKernel G x :=
  mem_germKernel_of_fixes_cechIntersection U (TauCeti.TopCat.CechIndex.singleton i) hx hfix

/-- Under an open cover `U`, two parallel arrows are related by `germRel` iff there exists a
cover index `i` and an open neighbourhood `V ≤ (cechOpenDiagram U).obj (CechIndex.singleton i)`
of `a.back` on which `f.hom` and `f'.hom` agree. -/
theorem germRel_iff_exists_open_le_cechSingleton (hU : IsOpenCover U)
    {a b : ActionCategory G X} {f f' : a ⟶ b} :
    TauCeti.ActionGroupoid.germRel G X f f' ↔
      ∃ i : ι, ∃ V : Opens X,
        V ≤ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) ∧
          a.back ∈ V ∧ ∀ y ∈ V, (f.hom : G) • y = (f'.hom : G) • y := by
  constructor
  · intro h
    rw [TauCeti.ActionGroupoid.germRel_iff, eventually_nhds_iff] at h
    obtain ⟨W, hWsub, hWopen, haW⟩ := h
    obtain ⟨i, hai⟩ := cechOpenCover_exists_singleton_mem U hU a.back
    let V : Opens X :=
      ⟨W, hWopen⟩ ⊓ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i)
    refine ⟨i, V, inf_le_right, ⟨haW, hai⟩, fun y hy ↦ hWsub y hy.1⟩
  · rintro ⟨_, V, _, haV, heq⟩
    rw [TauCeti.ActionGroupoid.germRel_iff]
    filter_upwards [V.isOpen.mem_nhds haV] with y hy
    exact heq y hy

/-- Under an open cover `U`, two parallel arrows are related by `germRel` iff for every cover
index `i` containing `a.back`, there is an open neighbourhood `V ≤ (cechOpenDiagram U).obj
(CechIndex.singleton i)` of `a.back` on which `f.hom` and `f'.hom` agree. -/
theorem germRel_iff_forall_cechSingleton_exists_open (hU : IsOpenCover U)
    {a b : ActionCategory G X} {f f' : a ⟶ b} :
    TauCeti.ActionGroupoid.germRel G X f f' ↔
      ∀ i : ι,
        a.back ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) →
        ∃ V : Opens X,
          V ≤ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) ∧
            a.back ∈ V ∧ ∀ y ∈ V, (f.hom : G) • y = (f'.hom : G) • y := by
  constructor
  · intro h i hai
    rw [TauCeti.ActionGroupoid.germRel_iff, eventually_nhds_iff] at h
    obtain ⟨W, hWsub, hWopen, haW⟩ := h
    let V : Opens X :=
      ⟨W, hWopen⟩ ⊓ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i)
    exact ⟨V, inf_le_right, ⟨haW, hai⟩, fun y hy ↦ hWsub y hy.1⟩
  · intro h
    obtain ⟨i, hai⟩ := cechOpenCover_exists_singleton_mem U hU a.back
    obtain ⟨V, _, haV, heq⟩ := h i hai
    rw [TauCeti.ActionGroupoid.germRel_iff]
    filter_upwards [V.isOpen.mem_nhds haV] with y hy
    exact heq y hy

/-- Under an open cover `U`, if `f.hom` and `f'.hom` agree on every singleton cover member of
`cechOpenDiagram U` containing `a.back`, then `germRel G X f f'` and
`(toEffective G X).map f = (toEffective G X).map f'`. -/
theorem germRel_of_cechOpenCover_mem_agreement (hU : IsOpenCover U)
    {a b : ActionCategory G X} {f f' : a ⟶ b}
    (hagree : ∀ i : ι,
      a.back ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) →
      ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i),
        (f.hom : G) • y = (f'.hom : G) • y) :
    TauCeti.ActionGroupoid.germRel G X f f' ∧
      (TauCeti.ActionGroupoid.toEffective G X).map f =
        (TauCeti.ActionGroupoid.toEffective G X).map f' := by
  obtain ⟨i, hai⟩ := cechOpenCover_exists_singleton_mem U hU a.back
  exact germRel_of_smul_eq_on_cechSingleton U i hai (hagree i hai)

/-- Under an open cover `U`, if `f.hom` and `f'.hom` agree on every singleton cover member of
`cechOpenDiagram U`, then `germRel G X f f'` and `(toEffective G X).map f = (toEffective G X).map
f'`. -/
theorem germRel_of_cechOpenCover_agreement (hU : IsOpenCover U)
    {a b : ActionCategory G X} {f f' : a ⟶ b}
    (hagree : ∀ i : ι,
      ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i),
        (f.hom : G) • y = (f'.hom : G) • y) :
    TauCeti.ActionGroupoid.germRel G X f f' ∧
      (TauCeti.ActionGroupoid.toEffective G X).map f =
        (TauCeti.ActionGroupoid.toEffective G X).map f' :=
  germRel_of_cechOpenCover_mem_agreement U hU fun i _ y hy ↦ hagree i y hy

/-- Under an open cover `U`, `g ∈ germKernel G x` iff there exists a cover index `i` and an open
neighbourhood `V ≤ (cechOpenDiagram U).obj (CechIndex.singleton i)` of `x` fixed pointwise by
`g`. -/
theorem mem_germKernel_iff_exists_open_le_cechSingleton (hU : IsOpenCover U) {x : X} {g : G} :
    g ∈ TauCeti.MulAction.germKernel G x ↔
      ∃ i : ι, ∃ V : Opens X,
        V ≤ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) ∧
          x ∈ V ∧ ∀ y ∈ V, g • y = y := by
  constructor
  · intro hg
    rw [TauCeti.MulAction.mem_germKernel, eventually_nhds_iff] at hg
    obtain ⟨W, hWsub, hWopen, hxW⟩ := hg
    obtain ⟨i, hxi⟩ := cechOpenCover_exists_singleton_mem U hU x
    let V : Opens X :=
      ⟨W, hWopen⟩ ⊓ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i)
    exact ⟨i, V, inf_le_right, ⟨hxW, hxi⟩, fun y hy ↦ hWsub y hy.1⟩
  · rintro ⟨_, V, _, hxV, hfix⟩
    rw [TauCeti.MulAction.mem_germKernel]
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    exact hfix y hy

section Refinement

variable {κ : Type w} (V : κ → Opens X) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i))

/-- Compatibility of `TauCeti.TopCat.cechRefinement` with `germRel` and `toEffective`:
agreement of two parallel arrows on a coarser Čech intersection `(cechOpenDiagram V).obj
((CechIndex.map r).obj s)` pulls back along `cechRefinement U V r hr s` to agreement on
`(cechOpenDiagram U).obj s`, yielding `germRel G X f f'` and equality in `Effective G X` at
`a.back = cechInclusion V _ (cechRefinement U V r hr s x)`. -/
theorem cechRefinement_germRel_compat
    (s : TauCeti.TopCat.CechIndex ι) (x : (TauCeti.TopCat.cechTopDiagram U).obj s)
    {a b : ActionCategory G X} {f f' : a ⟶ b}
    (ha : a.back = TauCeti.TopCat.cechInclusion V ((TauCeti.TopCat.CechIndex.map r).obj s)
      (TauCeti.TopCat.cechRefinement U V r hr s x))
    (heq : ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram V).obj ((TauCeti.TopCat.CechIndex.map r).obj s),
      (f.hom : G) • y = (f'.hom : G) • y) :
    TauCeti.ActionGroupoid.germRel G X f f' ∧
      (TauCeti.ActionGroupoid.toEffective G X).map f =
        (TauCeti.ActionGroupoid.toEffective G X).map f' ∧
      (∀ y ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s, (f.hom : G) • y = (f'.hom : G) • y) := by
  have hle : (TauCeti.TopCat.cechOpenDiagram U).obj s ≤
      (TauCeti.TopCat.cechOpenDiagram V).obj ((TauCeti.TopCat.CechIndex.map r).obj s) := by
    simp only [TauCeti.TopCat.cechOpenDiagram_obj]
    exact TauCeti.TopCat.cechIntersection_le_refinement U V r hr s
  have hsub : ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s,
      (f.hom : G) • y = (f'.hom : G) • y := fun y hy ↦ heq y (hle hy)
  have hinc : TauCeti.TopCat.cechInclusion V ((TauCeti.TopCat.CechIndex.map r).obj s)
      (TauCeti.TopCat.cechRefinement U V r hr s x) = TauCeti.TopCat.cechInclusion U s x := by
    have hcomp := congrArg (fun φ : (TauCeti.TopCat.cechTopDiagram U).obj s ⟶ X ↦ φ x)
      (TauCeti.TopCat.cechRefinement_comp_inclusion U V r hr s)
    simpa [TopCat.hom_comp] using hcomp
  have haU : a.back ∈ (TauCeti.TopCat.cechOpenDiagram U).obj s := by
    rw [ha, hinc]
    exact cechInclusion_mem_cechOpenDiagram U s x
  obtain ⟨hgerm, hmap⟩ := germRel_of_smul_eq_on_cechIntersection U s haU hsub
  exact ⟨hgerm, hmap, hsub⟩

/-- Compatibility of `TauCeti.TopCat.cechRefinement` with `germKernel`: an element fixing a
coarser Čech intersection `(cechOpenDiagram V).obj ((CechIndex.map r).obj s)` lies in the germ
kernel at the ambient point of `cechRefinement U V r hr s x`. -/
theorem cechRefinement_mem_germKernel_compat
    (s : TauCeti.TopCat.CechIndex ι) (x : (TauCeti.TopCat.cechTopDiagram U).obj s) {g : G}
    (hfix : ∀ y ∈ (TauCeti.TopCat.cechOpenDiagram V).obj ((TauCeti.TopCat.CechIndex.map r).obj s),
      g • y = y) :
    g ∈ TauCeti.MulAction.germKernel G
      (TauCeti.TopCat.cechInclusion V ((TauCeti.TopCat.CechIndex.map r).obj s)
        (TauCeti.TopCat.cechRefinement U V r hr s x)) := by
  have hmem : TauCeti.TopCat.cechInclusion V ((TauCeti.TopCat.CechIndex.map r).obj s)
      (TauCeti.TopCat.cechRefinement U V r hr s x) ∈
      (TauCeti.TopCat.cechOpenDiagram V).obj ((TauCeti.TopCat.CechIndex.map r).obj s) :=
    cechInclusion_mem_cechOpenDiagram V ((TauCeti.TopCat.CechIndex.map r).obj s)
      (TauCeti.TopCat.cechRefinement U V r hr s x)
  exact mem_germKernel_of_fixes_cechIntersection V ((TauCeti.TopCat.CechIndex.map r).obj s) hmem
    hfix

/-- Invariance of Čech-local `germRel` characterization under cover refinement: if `U` and `V`
are open covers and `r` refines `U` into `V`, local agreement inside a singleton of `V` is
equivalent to local agreement inside a singleton of `U`. -/
theorem cechRefinement_germRel_iff (hU : IsOpenCover U) (hV : IsOpenCover V)
    {a b : ActionCategory G X} {f f' : a ⟶ b} :
    (∃ j : κ, ∃ W : Opens X,
      W ≤ (TauCeti.TopCat.cechOpenDiagram V).obj (TauCeti.TopCat.CechIndex.singleton j) ∧
        a.back ∈ W ∧ ∀ y ∈ W, (f.hom : G) • y = (f'.hom : G) • y) ↔
      (∃ i : ι, ∃ W : Opens X,
        W ≤ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) ∧
          a.back ∈ W ∧ ∀ y ∈ W, (f.hom : G) • y = (f'.hom : G) • y) :=
  (germRel_iff_exists_open_le_cechSingleton V hV).symm.trans
    (germRel_iff_exists_open_le_cechSingleton U hU)

end Refinement

end CechLocality

section KernelIdentities

/-- The functor congruence `homRel` of the effective projection `TauCeti.ActionGroupoid.toEffective`
is identically the action germ relation `TauCeti.ActionGroupoid.germRel`. -/
theorem toEffective_kernel_eq_ineffectiveGermRel (G X : Type*) [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] :
    (TauCeti.ActionGroupoid.toEffective G X).homRel = TauCeti.ActionGroupoid.germRel G X := by
  funext a b f f'
  rw [eq_iff_iff, Functor.homRel_iff, TauCeti.ActionGroupoid.toEffective_map_eq_iff,
    TauCeti.ActionGroupoid.germRel_iff]

/-- When `G` carries the discrete topology, the functor congruence `homRel` of
`TauCeti.ActionGroupoid.toEffective` equals the étale groupoid germ relation
`TauCeti.germRel (ActionCategory G X)`. -/
theorem toEffective_kernel_eq_etaleGermRel (G X : Type*) [Group G] [MulAction G X]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [ContinuousConstSMul G X] :
    (TauCeti.ActionGroupoid.toEffective G X).homRel =
      TauCeti.germRel (CategoryTheory.ActionCategory G X) :=
  (toEffective_kernel_eq_ineffectiveGermRel G X).trans TauCeti.germRel_actionCategory.symm

/-- For a discrete group acting continuously on `X`, the kernel of `(toEffective G X).mapAut a`
on vertex automorphisms equals the étale `ineffectiveKernel` of `ActionCategory G X` at `a`. -/
theorem ker_mapAut_toEffective_eq_ineffectiveKernel (G X : Type*) [Group G] [MulAction G X]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [ContinuousConstSMul G X]
    [TauCeti.IsTopologicalGroupoid (CategoryTheory.ActionCategory G X)]
    (a : CategoryTheory.ActionCategory G X) :
    ((TauCeti.ActionGroupoid.toEffective G X).mapAut a).ker =
      TauCeti.ineffectiveKernel (TauCeti.ActionGroupoid.isLocalHomeomorph_source G X) a := by
  ext g
  rw [MonoidHom.mem_ker, TauCeti.mem_ineffectiveKernel,
    TauCeti.mem_ineffectiveArrows_actionCategory_iff, Aut.ext_iff, Iso.ext_iff,
    Aut.one_asIso, Iso.refl_hom, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
    TauCeti.ActionGroupoid.toEffective_map_eq_id_iff]

/-- The vertex-group kernel of `(toEffective G X).mapAut a` has the same cardinality as both the
étale `ineffectiveKernel` at `a` and `germKernel G a.back`. -/
theorem card_ker_mapAut_toEffective_eq_card_germKernel (G X : Type*) [Group G] [MulAction G X]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [ContinuousConstSMul G X]
    [TauCeti.IsTopologicalGroupoid (CategoryTheory.ActionCategory G X)]
    (a : CategoryTheory.ActionCategory G X) :
    Nat.card ((TauCeti.ActionGroupoid.toEffective G X).mapAut a).ker =
      Nat.card (TauCeti.MulAction.germKernel G a.back) := by
  rw [ker_mapAut_toEffective_eq_ineffectiveKernel G X a]
  let e : TauCeti.ineffectiveKernel (TauCeti.ActionGroupoid.isLocalHomeomorph_source G X) a ≃
      TauCeti.MulAction.germKernel G a.back :=
    { toFun := fun g ↦
        ⟨g.1.asIso.hom.hom,
          (TauCeti.mem_ineffectiveArrows_actionCategory_iff (G := G) (X := X)).mp
            ((TauCeti.mem_ineffectiveKernel _).mp g.2)⟩
      invFun := fun g ↦
        ⟨Aut.of ((Groupoid.isoEquivHom a a).symm
            (Functor.Elements.homMk g.1
              ((TauCeti.MulAction.germKernel_le_stabilizer a.back g.2)))),
          (TauCeti.mem_ineffectiveKernel _).mpr
            ((TauCeti.mem_ineffectiveArrows_actionCategory_iff (G := G) (X := X)).mpr g.2)⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        apply Aut.ext
        apply Iso.ext
        exact Functor.Elements.hom_ext rfl
      right_inv := fun g ↦ Subtype.ext rfl }
  exact Nat.card_congr e

/-- Effective reduction identifies the isomorphism-class spaces of `ActionCategory G X` and
`Effective G X` in bijection with the coarse orbit space. -/
theorem exists_actionGroupoid_coarse_equiv_effective_coarse (G X : Type*) [Group G] [MulAction G X]
    [TopologicalSpace X] :
    Nonempty (Quotient (isIsomorphicSetoid (CategoryTheory.ActionCategory G X)) ≃
      Quotient (isIsomorphicSetoid (TauCeti.ActionGroupoid.Effective G X))) :=
  ⟨(TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses G X).toEquiv.symm.trans
    (TauCeti.ActionGroupoid.Effective.orbitQuotientEquivIsomorphismClasses G X)⟩

end KernelIdentities

section FaithfulnessAndEquivalence

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- The effective projection `TauCeti.ActionGroupoid.toEffective G X` is faithful iff every
element of `G` that fixes a nonempty open subset of `X` pointwise is `1`. -/
theorem toEffective_faithful_iff_eq_one_of_fixes_nonempty_open [ContinuousConstSMul G X] :
    (TauCeti.ActionGroupoid.toEffective G X).Faithful ↔
      ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1 := by
  rw [TauCeti.ActionGroupoid.toEffective_faithful_iff]
  constructor
  · intro hbot g U hU ⟨x, hxU⟩ hfix
    have hg : g ∈ TauCeti.MulAction.germKernel G x := by
      rw [TauCeti.MulAction.mem_germKernel]
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact hfix y hy
    simpa [hbot x] using hg
  · intro hopen x
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [TauCeti.MulAction.mem_germKernel_iff_mem_interior_fixedBy] at hg
    exact hopen g (interior (MulAction.fixedBy X g)) isOpen_interior ⟨x, hg⟩
      fun y hy ↦ interior_subset hy

/-- Under the topological faithfulness condition `hopen`, the effective quotient admits an explicit
strict inverse functor `Effective G X ⥤ ActionCategory G X`. -/
@[expose] def toEffectiveStrictInv
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1) :
    TauCeti.ActionGroupoid.Effective G X ⥤ CategoryTheory.ActionCategory G X :=
  TauCeti.ActionGroupoid.Effective.lift (𝟭 (CategoryTheory.ActionCategory G X))
    fun a _ f f' hgerm ↦ by
      have hgerm' : (f.hom : G)⁻¹ * f'.hom ∈ TauCeti.MulAction.germKernel G a.back :=
        TauCeti.ActionGroupoid.germRel_iff_mem_germKernel.mp hgerm
      have hint : a.back ∈ interior (MulAction.fixedBy X ((f.hom : G)⁻¹ * f'.hom)) :=
        TauCeti.MulAction.mem_germKernel_iff_mem_interior_fixedBy.mp hgerm'
      have hone : (f.hom : G)⁻¹ * f'.hom = 1 :=
        hopen _ (interior (MulAction.fixedBy X ((f.hom : G)⁻¹ * f'.hom))) isOpen_interior
          ⟨a.back, hint⟩ fun y hy ↦ interior_subset hy
      exact Functor.Elements.hom_ext (inv_mul_eq_one.mp hone)

/-- On objects, `toEffectiveStrictInv hopen` recovers the underlying object `y.as` of
`ActionCategory G X`. -/
@[simp]
theorem toEffectiveStrictInv_obj
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1)
    (y : TauCeti.ActionGroupoid.Effective G X) :
    (toEffectiveStrictInv hopen).obj y = y.as :=
  rfl

/-- Applying `toEffectiveStrictInv hopen` to the image of a morphism under `toEffective G X`
recovers the original morphism. -/
@[simp]
theorem toEffectiveStrictInv_map_toEffective
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1)
    {a b : CategoryTheory.ActionCategory G X} (f : a ⟶ b) :
    (toEffectiveStrictInv hopen).map ((TauCeti.ActionGroupoid.toEffective G X).map f) = f :=
  rfl

/-- Composing `toEffective G X` with `toEffectiveStrictInv hopen` yields the identity functor on
`ActionCategory G X`. -/
@[simp]
theorem toEffective_comp_toEffectiveStrictInv
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1) :
    TauCeti.ActionGroupoid.toEffective G X ⋙ toEffectiveStrictInv hopen =
      𝟭 (CategoryTheory.ActionCategory G X) :=
  TauCeti.ActionGroupoid.Effective.toEffective_comp_lift _ _

/-- Composing `toEffectiveStrictInv hopen` with `toEffective G X` yields the identity functor on
`Effective G X`. -/
@[simp]
theorem toEffectiveStrictInv_comp_toEffective
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1) :
    toEffectiveStrictInv hopen ⋙ TauCeti.ActionGroupoid.toEffective G X =
      𝟭 (TauCeti.ActionGroupoid.Effective G X) := by
  apply TauCeti.ActionGroupoid.Effective.ext_functor
  rw [← Functor.assoc, toEffective_comp_toEffectiveStrictInv, Functor.id_comp, Functor.comp_id]

/-- Applying `toEffective G X` after `toEffectiveStrictInv hopen` on any morphism in
`Effective G X` is the identity. -/
@[simp]
theorem toEffective_map_toEffectiveStrictInv_map
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1)
    {x y : TauCeti.ActionGroupoid.Effective G X} (φ : x ⟶ y) :
    (TauCeti.ActionGroupoid.toEffective G X).map ((toEffectiveStrictInv hopen).map φ) = φ := by
  obtain ⟨f, hf⟩ := (TauCeti.ActionGroupoid.toEffective G X).map_surjective φ
  rw [← hf]
  exact congrArg (TauCeti.ActionGroupoid.toEffective G X).map
    (toEffectiveStrictInv_map_toEffective hopen f)

/-- Under `hopen`, `ActionCategory G X` and `Effective G X` are strictly isomorphic as objects
of `CategoryTheory.Cat`. -/
@[expose]
def faithfulActionToEffectiveIso
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1) :
    CategoryTheory.Cat.of (CategoryTheory.ActionCategory G X) ≅
      CategoryTheory.Cat.of (TauCeti.ActionGroupoid.Effective G X) where
  hom := (TauCeti.ActionGroupoid.toEffective G X).toCatHom
  inv := (toEffectiveStrictInv hopen).toCatHom
  hom_inv_id := by
    apply CategoryTheory.Cat.ext
    simp
  inv_hom_id := by
    apply CategoryTheory.Cat.ext
    simp

/-- The forward morphism of `faithfulActionToEffectiveIso hopen` is
`(toEffective G X).toCatHom`. -/
@[simp]
theorem faithfulActionToEffectiveIso_hom
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1) :
    (faithfulActionToEffectiveIso hopen).hom =
      (TauCeti.ActionGroupoid.toEffective G X).toCatHom :=
  rfl

/-- The inverse morphism of `faithfulActionToEffectiveIso hopen` is
`(toEffectiveStrictInv hopen).toCatHom`. -/
@[simp]
theorem faithfulActionToEffectiveIso_inv
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1) :
    (faithfulActionToEffectiveIso hopen).inv = (toEffectiveStrictInv hopen).toCatHom :=
  rfl

/-- Under `hopen`, the action groupoid `ActionCategory G X` is categorically equivalent to its
effective quotient `Effective G X`. -/
def faithfulActionToEffectiveEquivalence
    (hopen : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1) :
    CategoryTheory.ActionCategory G X ≌ TauCeti.ActionGroupoid.Effective G X :=
  CategoryTheory.Cat.equivOfIso (faithfulActionToEffectiveIso hopen)

/-- `toEffective G X` is an equivalence of categories iff every element of `G` fixing a nonempty
open subset of `X` pointwise is `1`. -/
theorem toEffective_isEquivalence_iff_eq_one_of_fixes_nonempty_open [ContinuousConstSMul G X] :
    (TauCeti.ActionGroupoid.toEffective G X).IsEquivalence ↔
      ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = y) → g = 1 := by
  constructor
  · intro heq
    have : (TauCeti.ActionGroupoid.toEffective G X).Faithful := heq.faithful
    exact (toEffective_faithful_iff_eq_one_of_fixes_nonempty_open).mp this
  · intro hopen
    exact (faithfulActionToEffectiveEquivalence hopen).isEquivalence_functor

end FaithfulnessAndEquivalence

section CechFaithfulness

variable {G : Type*} {X : TopCat.{v}} [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- Over a Čech open cover `U : ι → Opens X`, `toEffective G X` is faithful iff every element of
`G` fixing a nonempty open set `V ≤ (cechOpenDiagram U).obj (CechIndex.singleton i)` is `1`. -/
theorem toEffective_faithful_iff_cechOpenCover
    {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) :
    (TauCeti.ActionGroupoid.toEffective G X).Faithful ↔
      ∀ (g : G) (i : ι) (V : Opens X),
        V ≤ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) →
        (V : Set X).Nonempty → (∀ y ∈ V, g • y = y) → g = 1 := by
  rw [toEffective_faithful_iff_eq_one_of_fixes_nonempty_open]
  constructor
  · intro hopen g _ V _ hVne hfix
    exact hopen g (V : Set X) V.isOpen hVne hfix
  · intro hcov g W hW ⟨x, hxW⟩ hfix
    obtain ⟨i, hxi⟩ := cechOpenCover_exists_singleton_mem U hU x
    let V : Opens X :=
      ⟨W, hW⟩ ⊓ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i)
    exact hcov g i V inf_le_right ⟨x, hxW, hxi⟩ fun y hy ↦ hfix y hy.1

/-- Over a Čech open cover `U : ι → Opens X`, `toEffective G X` is an equivalence iff every
element of `G` fixing a nonempty open subset of a singleton cover member is `1`. -/
theorem toEffective_isEquivalence_iff_cechOpenCover
    {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) :
    (TauCeti.ActionGroupoid.toEffective G X).IsEquivalence ↔
      ∀ (g : G) (i : ι) (V : Opens X),
        V ≤ (TauCeti.TopCat.cechOpenDiagram U).obj (TauCeti.TopCat.CechIndex.singleton i) →
        (V : Set X).Nonempty → (∀ y ∈ V, g • y = y) → g = 1 := by
  rw [toEffective_isEquivalence_iff_eq_one_of_fixes_nonempty_open,
    ← toEffective_faithful_iff_eq_one_of_fixes_nonempty_open,
    toEffective_faithful_iff_cechOpenCover U hU]

end CechFaithfulness

section TrivialAndReflectionWitnesses

/-- A dedicated wrapper around a space `X` carrying the trivial action of any group, avoiding
orphan instances on `X` itself. -/
@[ext]
structure TrivialActionSpace (X : Type u) where of ::
  /-- The underlying point in `X`. -/
  val : X

namespace TrivialActionSpace

variable {X : Type u}

/-- `Inhabited` instance on `TrivialActionSpace X` lifted from `X`. -/
instance instInhabited [Inhabited X] : Inhabited (TrivialActionSpace X) :=
  ⟨⟨default⟩⟩

/-- `Nonempty` instance on `TrivialActionSpace X` lifted from `X`. -/
instance instNonempty [Nonempty X] : Nonempty (TrivialActionSpace X) :=
  ‹Nonempty X›.map of

/-- Induced topology on `TrivialActionSpace X` pulled back along `TrivialActionSpace.val`. -/
instance instTopologicalSpace [TopologicalSpace X] :
    TopologicalSpace (TrivialActionSpace X) :=
  TopologicalSpace.induced TrivialActionSpace.val inferInstance

/-- Canonical equivalence between `TrivialActionSpace X` and `X`. -/
@[expose] def equiv (X : Type u) : TrivialActionSpace X ≃ X where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical homeomorphism between `TrivialActionSpace X` and `X`. -/
@[expose] def homeomorph (X : Type u) [TopologicalSpace X] : TrivialActionSpace X ≃ₜ X :=
  (equiv X).toHomeomorphOfIsInducing ⟨rfl⟩

/-- `T2Space` instance on `TrivialActionSpace X` transported from `X`. -/
instance instT2Space [TopologicalSpace X] [T2Space X] : T2Space (TrivialActionSpace X) :=
  (homeomorph X).symm.t2Space

/-- Unwrapping `TrivialActionSpace.of x` recovers `x`. -/
@[simp]
theorem val_of (x : X) : (of x).val = x :=
  rfl

/-- The canonical equivalence `TrivialActionSpace.equiv X` evaluates to the underlying point
`x.val`. -/
@[simp]
theorem equiv_apply (x : TrivialActionSpace X) : equiv X x = x.val :=
  rfl

/-- The inverse of `TrivialActionSpace.equiv X` wraps a point `x : X` in `TrivialActionSpace X`.
-/
@[simp]
theorem equiv_symm_apply (x : X) : (equiv X).symm x = ⟨x⟩ :=
  rfl

/-- The canonical homeomorphism `TrivialActionSpace.homeomorph X` evaluates to the underlying point
`x.val`. -/
@[simp]
theorem homeomorph_apply [TopologicalSpace X] (x : TrivialActionSpace X) :
    homeomorph X x = x.val :=
  rfl

/-- The inverse of `TrivialActionSpace.homeomorph X` wraps a point `x : X` in
`TrivialActionSpace X`. -/
@[simp]
theorem homeomorph_symm_apply [TopologicalSpace X] (x : X) :
    (homeomorph X).symm x = ⟨x⟩ :=
  rfl

/-- Trivial scalar multiplication of `G` on `TrivialActionSpace X`. -/
instance instSMul (G : Type*) (X : Type u) : SMul G (TrivialActionSpace X) where
  smul _ x := x

/-- Trivial monoid action of `G` on `TrivialActionSpace X`. -/
instance instMulAction (G : Type*) (X : Type u) [Monoid G] :
    MulAction G (TrivialActionSpace X) where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Continuity of the trivial constant scalar multiplication on `TrivialActionSpace X`. -/
instance instContinuousConstSMul (G : Type*) (X : Type u) [TopologicalSpace X] :
    ContinuousConstSMul G (TrivialActionSpace X) where
  continuous_const_smul _ := continuous_id

/-- Every group element acts trivially on `TrivialActionSpace X`. -/
@[simp]
theorem smul_eq (G : Type*) {X : Type u} (g : G) (x : TrivialActionSpace X) :
    g • x = x :=
  rfl

end TrivialActionSpace

/-- Every element of a group `G` lies in the germ kernel at every point of `TrivialActionSpace X`.
-/
@[simp]
theorem germKernel_trivialActionSpace_eq_top_of_group (G : Type*) {X : Type u}
    [Group G] [TopologicalSpace X] (x : TrivialActionSpace X) :
    TauCeti.MulAction.germKernel G x = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  rw [TauCeti.MulAction.mem_germKernel]
  exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- The stabilizer of every point in `TrivialActionSpace X` is the whole group `G`. -/
@[simp]
theorem stabilizer_trivialActionSpace_eq_top (G : Type*) {X : Type u}
    [Group G] [TopologicalSpace X] (x : TrivialActionSpace X) :
    MulAction.stabilizer G x = ⊤ :=
  le_antisymm le_top (by
    rw [← germKernel_trivialActionSpace_eq_top_of_group G x]
    exact TauCeti.MulAction.germKernel_le_stabilizer x)

/-- At every point of `TrivialActionSpace ℝ`, the germ kernel of `ℤˣ` is the entire group `ℤˣ`.
-/
theorem germKernel_trivialActionSpace_eq_top (x : TrivialActionSpace ℝ) :
    TauCeti.MulAction.germKernel ℤˣ x = ⊤ :=
  germKernel_trivialActionSpace_eq_top_of_group ℤˣ x

/-- Explicit group isomorphism identifying `ℤˣ` with `Multiplicative (ZMod 2)`. -/
@[expose] def unitsIntMulEquivZMod2 : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if u = 1 then (0 : ZMod 2) else 1)
  invFun z := if z.toAdd = 0 then (1 : ℤˣ) else (-1 : ℤˣ)
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv z := by
    cases z using Multiplicative.rec with
    | ofAdd a => fin_cases a <;> decide
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide

/-- The isomorphism `unitsIntMulEquivZMod2` sends `1 : ℤˣ` to `Multiplicative.ofAdd (0 : ZMod 2)`.
-/
@[simp]
theorem unitsIntMulEquivZMod2_one :
    unitsIntMulEquivZMod2 (1 : ℤˣ) = Multiplicative.ofAdd (0 : ZMod 2) :=
  rfl

/-- The isomorphism `unitsIntMulEquivZMod2` sends `-1 : ℤˣ` to
`Multiplicative.ofAdd (1 : ZMod 2)`. -/
@[simp]
theorem unitsIntMulEquivZMod2_neg_one :
    unitsIntMulEquivZMod2 (-1 : ℤˣ) = Multiplicative.ofAdd (1 : ZMod 2) :=
  by decide

/-- `Multiplicative (ZMod 2)` is cyclic, generated by `Multiplicative.ofAdd 1`. -/
theorem isCyclic_multiplicative_zmod2 : IsCyclic (Multiplicative (ZMod 2)) := by
  refine ⟨⟨Multiplicative.ofAdd (1 : ZMod 2), fun x ↦ ?_⟩⟩
  cases x using Multiplicative.rec with
  | ofAdd a =>
    fin_cases a
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- The unit group `ℤˣ` is cyclic. -/
theorem isCyclic_unitsInt : IsCyclic ℤˣ :=
  (MulEquiv.isCyclic unitsIntMulEquivZMod2).mpr isCyclic_multiplicative_zmod2

/-- For the reflection action of `ℤˣ` on `ℝ`, the germ kernel at every point `x : ℝ` is trivial.
-/
theorem germKernel_unitsInt_real_eq_bot (x : ℝ) :
    TauCeti.MulAction.germKernel ℤˣ x = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · rw [TauCeti.MulAction.mem_germKernel, Metric.eventually_nhds_iff] at hu
    obtain ⟨ε, hε, hball⟩ := hu
    have h1 : (-1 : ℤˣ) • x = x := hball (by simpa [Real.dist_eq] using hε)
    have h2 : (-1 : ℤˣ) • (x + ε / 2) = x + ε / 2 := hball (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    rw [Units.smul_def] at h1 h2
    have h1' : -x = x := by simpa using h1
    have h2' : -x + -(ε / 2) = x + ε / 2 := by simpa using h2
    linarith

/-- The stabilizer of `0 : ℝ` under the reflection action of `ℤˣ` is all of `ℤˣ`. -/
theorem stabilizer_unitsInt_real_zero :
    MulAction.stabilizer ℤˣ (0 : ℝ) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro u
  rw [MulAction.mem_stabilizer_iff, Units.smul_def]
  simp

/-- Away from `0`, the stabilizer of `x : ℝ` under the reflection action of `ℤˣ` is trivial. -/
theorem stabilizer_unitsInt_real_ne_zero {x : ℝ} (hx : x ≠ 0) :
    MulAction.stabilizer ℤˣ x = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · rw [MulAction.mem_stabilizer_iff, Units.smul_def] at hu
    have hu' : -x = x := by simpa using hu
    exact False.elim (hx (by linarith))

/-- Any element of `ℤˣ` fixing a nonempty open subset of `ℝ` pointwise is `1`. -/
private theorem eq_one_of_unitsInt_fixes_nonempty_open_real
    (g : ℤˣ) (U : Set ℝ) (hU : IsOpen U) (hUne : U.Nonempty) (hfix : ∀ y ∈ U, g • y = y) :
    g = 1 := by
  obtain ⟨x, hx⟩ := hUne
  have hg : g ∈ TauCeti.MulAction.germKernel ℤˣ x := by
    rw [TauCeti.MulAction.mem_germKernel]
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfix y hy
  simpa [germKernel_unitsInt_real_eq_bot x] using hg

/-- The effective projection for the reflection action of `ℤˣ` on `ℝ` is faithful. -/
theorem faithful_toEffective_unitsInt_real :
    (TauCeti.ActionGroupoid.toEffective ℤˣ ℝ).Faithful :=
  (toEffective_faithful_iff_eq_one_of_fixes_nonempty_open).mpr
    eq_one_of_unitsInt_fixes_nonempty_open_real

/-- The effective projection for the reflection action of `ℤˣ` on `ℝ` is an equivalence of
categories. -/
theorem isEquivalence_toEffective_unitsInt_real :
    (TauCeti.ActionGroupoid.toEffective ℤˣ ℝ).IsEquivalence :=
  (toEffective_isEquivalence_iff_eq_one_of_fixes_nonempty_open).mpr
    eq_one_of_unitsInt_fixes_nonempty_open_real

/-- Explicit isomorphism in `CategoryTheory.Cat` between `ActionCategory ℤˣ ℝ` and its effective
quotient `Effective ℤˣ ℝ`. -/
def reflectionGroupoidToEffectiveIso :
    CategoryTheory.Cat.of (CategoryTheory.ActionCategory ℤˣ ℝ) ≅
      CategoryTheory.Cat.of (TauCeti.ActionGroupoid.Effective ℤˣ ℝ) :=
  faithfulActionToEffectiveIso eq_one_of_unitsInt_fixes_nonempty_open_real

/-- At `0 : ℝ`, the isotropy group of `Effective ℤˣ ℝ` has order `2`. -/
theorem card_aut_effective_unitsInt_real_zero :
    Nat.card (CategoryTheory.Aut (TauCeti.ActionGroupoid.Effective.objEquiv ℤˣ ℝ 0)) = 2 := by
  have heq :
      (TauCeti.MulAction.germKernel ℤˣ (0 : ℝ)).subgroupOf (MulAction.stabilizer ℤˣ (0 : ℝ)) =
        ⊥ := by
    simp [germKernel_unitsInt_real_eq_bot]
  let e1 := (TauCeti.ActionGroupoid.Effective.stabilizerQuotientMulEquivAut ℤˣ (0 : ℝ)).symm
  let e2 : MulAction.stabilizer ℤˣ (0 : ℝ) ⧸ (⊥ : Subgroup _) ≃*
      MulAction.stabilizer ℤˣ (0 : ℝ) := QuotientGroup.quotientBot
  let e3 : MulAction.stabilizer ℤˣ (0 : ℝ) ≃ ℤˣ :=
    (Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr stabilizer_unitsInt_real_zero.symm)).symm.toEquiv
  have hcard :
      Nat.card (CategoryTheory.Aut (TauCeti.ActionGroupoid.Effective.objEquiv ℤˣ ℝ 0)) =
        Nat.card ℤˣ := by
    calc Nat.card (CategoryTheory.Aut (TauCeti.ActionGroupoid.Effective.objEquiv ℤˣ ℝ 0))
        = Nat.card (MulAction.stabilizer ℤˣ (0 : ℝ) ⧸
            (TauCeti.MulAction.germKernel ℤˣ (0 : ℝ)).subgroupOf
              (MulAction.stabilizer ℤˣ (0 : ℝ))) := Nat.card_congr e1.toEquiv
      _ = Nat.card (MulAction.stabilizer ℤˣ (0 : ℝ) ⧸ (⊥ : Subgroup _)) := by rw [heq]
      _ = Nat.card (MulAction.stabilizer ℤˣ (0 : ℝ)) := Nat.card_congr e2.toEquiv
      _ = Nat.card ℤˣ := Nat.card_congr e3
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The effective projection for the trivial action of `ℤˣ` on `TrivialActionSpace ℝ` is not
faithful. -/
theorem not_faithful_toEffective_trivialActionSpace_real :
    ¬ (TauCeti.ActionGroupoid.toEffective ℤˣ (TrivialActionSpace ℝ)).Faithful := by
  intro hF
  have hbot := (TauCeti.ActionGroupoid.toEffective_faithful_iff.mp hF) ⟨0⟩
  rw [germKernel_trivialActionSpace_eq_top] at hbot
  have hmem : (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ) := by
    rw [← hbot]
    exact Subgroup.mem_top _
  rw [Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- The effective projection for the trivial action of `ℤˣ` on `TrivialActionSpace ℝ` is not an
equivalence of categories. -/
theorem not_isEquivalence_toEffective_trivialActionSpace_real :
    ¬ (TauCeti.ActionGroupoid.toEffective ℤˣ (TrivialActionSpace ℝ)).IsEquivalence :=
  fun hEq ↦ not_faithful_toEffective_trivialActionSpace_real hEq.faithful

/-- At `⟨0⟩ : TrivialActionSpace ℝ`, the isotropy group in `ActionCategory` has order `2`. -/
theorem card_aut_actionCategory_trivialActionSpace_real_zero :
    Nat.card (CategoryTheory.Aut
      (CategoryTheory.ActionCategory.objEquiv ℤˣ (TrivialActionSpace ℝ) ⟨0⟩)) = 2 := by
  let e1 := (CategoryTheory.ActionCategory.stabilizerMulEquivAut ℤˣ
    (⟨0⟩ : TrivialActionSpace ℝ)).symm
  let e2 : MulAction.stabilizer ℤˣ (⟨0⟩ : TrivialActionSpace ℝ) ≃ ℤˣ :=
    (Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr
        (stabilizer_trivialActionSpace_eq_top ℤˣ
          (⟨0⟩ : TrivialActionSpace ℝ)).symm)).symm.toEquiv
  rw [(Nat.card_congr e1.toEquiv).trans (Nat.card_congr e2),
    Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- At `⟨0⟩ : TrivialActionSpace ℝ`, the isotropy group in the effective quotient collapses to
order `1`. -/
theorem card_aut_effective_trivialActionSpace_real_zero :
    Nat.card (CategoryTheory.Aut
      (TauCeti.ActionGroupoid.Effective.objEquiv ℤˣ (TrivialActionSpace ℝ) ⟨0⟩)) = 1 := by
  have : Subsingleton (CategoryTheory.Aut
      (TauCeti.ActionGroupoid.Effective.objEquiv ℤˣ (TrivialActionSpace ℝ) ⟨0⟩)) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨ga, rfl⟩ := TauCeti.ActionGroupoid.Effective.stabilizerToAut_surjective (G := ℤˣ)
      (⟨0⟩ : TrivialActionSpace ℝ) a
    obtain ⟨gb, rfl⟩ := TauCeti.ActionGroupoid.Effective.stabilizerToAut_surjective (G := ℤˣ)
      (⟨0⟩ : TrivialActionSpace ℝ) b
    have hker : ∀ g : MulAction.stabilizer ℤˣ (⟨0⟩ : TrivialActionSpace ℝ),
        TauCeti.ActionGroupoid.Effective.stabilizerToAut ℤˣ
          (⟨0⟩ : TrivialActionSpace ℝ) g = 1 := fun g ↦ by
      rw [← MonoidHom.mem_ker, TauCeti.ActionGroupoid.Effective.ker_stabilizerToAut,
        Subgroup.mem_subgroupOf, germKernel_trivialActionSpace_eq_top]
      exact Subgroup.mem_top _
    rw [hker ga, hker gb]
  exact Nat.card_unique

/-- Concrete `ℤ/2ℤ` separation witness contrasting the reflection action of `ℤˣ` on `ℝ` against
the trivial action of `ℤˣ` on `TrivialActionSpace ℝ`. -/
private theorem reflectionGroupoid_effective_witness :
    Nonempty (ℤˣ ≃* Multiplicative (ZMod 2)) ∧
      (TauCeti.ActionGroupoid.toEffective ℤˣ ℝ).Faithful ∧
      (TauCeti.ActionGroupoid.toEffective ℤˣ ℝ).IsEquivalence ∧
      Nonempty (CategoryTheory.Cat.of (CategoryTheory.ActionCategory ℤˣ ℝ) ≅
        CategoryTheory.Cat.of (TauCeti.ActionGroupoid.Effective ℤˣ ℝ)) ∧
      MulAction.stabilizer ℤˣ (0 : ℝ) = ⊤ ∧
      TauCeti.MulAction.germKernel ℤˣ (0 : ℝ) = ⊥ ∧
      Nat.card (CategoryTheory.Aut (TauCeti.ActionGroupoid.Effective.objEquiv ℤˣ ℝ 0)) = 2 ∧
      ¬ (TauCeti.ActionGroupoid.toEffective ℤˣ (TrivialActionSpace ℝ)).Faithful ∧
      ¬ (TauCeti.ActionGroupoid.toEffective ℤˣ (TrivialActionSpace ℝ)).IsEquivalence ∧
      Nat.card (CategoryTheory.Aut
        (CategoryTheory.ActionCategory.objEquiv ℤˣ (TrivialActionSpace ℝ) ⟨0⟩)) = 2 ∧
      Nat.card (CategoryTheory.Aut
        (TauCeti.ActionGroupoid.Effective.objEquiv ℤˣ (TrivialActionSpace ℝ) ⟨0⟩)) = 1 :=
  ⟨⟨unitsIntMulEquivZMod2⟩, faithful_toEffective_unitsInt_real,
    isEquivalence_toEffective_unitsInt_real, ⟨reflectionGroupoidToEffectiveIso⟩,
    stabilizer_unitsInt_real_zero, germKernel_unitsInt_real_eq_bot 0,
    card_aut_effective_unitsInt_real_zero, not_faithful_toEffective_trivialActionSpace_real,
    not_isEquivalence_toEffective_trivialActionSpace_real,
    card_aut_actionCategory_trivialActionSpace_real_zero,
    card_aut_effective_trivialActionSpace_real_zero⟩

/-- The `ℤˣ`-invariant subset `ℝ \ {0}` packaged as a `SubMulAction ℤˣ ℝ`. -/
def puncturedRealSubMulAction : SubMulAction ℤˣ ℝ where
  carrier := {x : ℝ | x ≠ 0}
  smul_mem' u x hx := by
    rw [Set.mem_ofPred_eq, Units.smul_def]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using hx

/-- The `⊤`-invariant subset `ℝ \ {0}` for inclusion charts into `ℤˣ ⋉ ℝ`. -/
def puncturedRealTopSubMulAction : SubMulAction (⊤ : Subgroup ℤˣ) ℝ where
  carrier := {x : ℝ | x ≠ 0}
  smul_mem' u x hx := by
    rw [Set.mem_ofPred_eq, Subgroup.smul_def, Units.smul_def]
    rcases Int.units_eq_one_or (u : ℤˣ) with hu | hu <;> simpa [hu] using hx

/-- The inclusion of `ActionCategory (⊤ : Subgroup ℤˣ) puncturedRealTopSubMulAction` into
`ActionCategory ℤˣ ℝ` is an open embedding on objects. -/
theorem isOpenEmbedding_puncturedRealSubMulAction_obj :
    IsOpenEmbedding
      (CategoryTheory.ActionCategory.inclusion puncturedRealTopSubMulAction).obj :=
  TauCeti.ActionGroupoid.isOpenEmbedding_inclusion_obj puncturedRealTopSubMulAction isOpen_ne

/-- The stabilizer of every point in `puncturedRealSubMulAction` is trivial. -/
theorem stabilizer_puncturedRealSubMulAction_eq_bot (x : puncturedRealSubMulAction) :
    MulAction.stabilizer ℤˣ x = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff] at hu
  have hmem : u ∈ MulAction.stabilizer ℤˣ (x : ℝ) := hu
  rw [stabilizer_unitsInt_real_ne_zero x.2] at hmem
  exact hmem

/-- The two-member open cover `{ (-∞, 0), (0, ∞) }` of `TopCat.of {x : ℝ // x ≠ 0}`, indexed
by `Bool`. -/
def puncturedRealCover : Bool → Opens (TopCat.of {x : ℝ // x ≠ 0})
  | false => ⟨{x | (x : ℝ) < 0}, isOpen_Iio.preimage continuous_subtype_val⟩
  | true => ⟨{x | 0 < (x : ℝ)}, isOpen_Ioi.preimage continuous_subtype_val⟩

/-- `puncturedRealCover` is an open cover of `TopCat.of {x : ℝ // x ≠ 0}`. -/
theorem puncturedRealCover_isOpenCover : IsOpenCover puncturedRealCover := by
  refine IsOpenCover.mk (top_le_iff.mp fun x _ ↦ ?_)
  rcases lt_or_gt_of_ne x.2 with hneg | hpos
  · exact Opens.mem_iSup.mpr ⟨false, hneg⟩
  · exact Opens.mem_iSup.mpr ⟨true, hpos⟩

/-- The two members of `puncturedRealCover` have empty intersection in `ℝ \ {0}`. -/
theorem puncturedRealCover_inter_eq_bot :
    (TauCeti.TopCat.cechOpenDiagram puncturedRealCover).obj
      (OrderDual.toDual ⟨{false, true}, by decide⟩) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [mem_cechOpenDiagram_obj_iff] at hx
  have hneg : (x : ℝ) < 0 := hx false (by decide)
  have hpos : 0 < (x : ℝ) := hx true (by decide)
  linarith

/-- Every point in a singleton cover member of `cechOpenDiagram puncturedRealCover` has trivial
`ℤˣ`-stabilizer and trivial `ℤˣ`-germ kernel. -/
theorem puncturedRealCover_singleton_stabilizer_eq_bot (b : Bool)
    (x : TopCat.of {x : ℝ // x ≠ 0})
    (hx : x ∈ (TauCeti.TopCat.cechOpenDiagram puncturedRealCover).obj
      (TauCeti.TopCat.CechIndex.singleton b)) :
    MulAction.stabilizer ℤˣ (x : ℝ) = ⊥ ∧
      TauCeti.MulAction.germKernel ℤˣ (x : ℝ) = ⊥ := by
  rw [TauCeti.TopCat.cechOpenDiagram_obj, TauCeti.TopCat.cechIntersection_singleton] at hx
  have hne : (x : ℝ) ≠ 0 := by
    cases b
    · exact ne_of_lt hx
    · exact ne_of_gt hx
  exact ⟨stabilizer_unitsInt_real_ne_zero hne, germKernel_unitsInt_real_eq_bot (x : ℝ)⟩

/-- Combined Čech open cover witness on `ℝ \ {0}` showing that `puncturedRealCover` covers
`TopCat.of {x : ℝ // x ≠ 0}`, has empty overlap, and has trivial `ℤˣ`-stabilizers and germ kernels
on every cover member. -/
private theorem puncturedRealCover_witness :
    IsOpenCover puncturedRealCover ∧
      (TauCeti.TopCat.cechOpenDiagram puncturedRealCover).obj
        (OrderDual.toDual ⟨{false, true}, by decide⟩) = ⊥ ∧
      (∀ (b : Bool) (x : TopCat.of {x : ℝ // x ≠ 0}),
        x ∈ (TauCeti.TopCat.cechOpenDiagram puncturedRealCover).obj
          (TauCeti.TopCat.CechIndex.singleton b) →
        MulAction.stabilizer ℤˣ (x : ℝ) = ⊥ ∧
          TauCeti.MulAction.germKernel ℤˣ (x : ℝ) = ⊥) :=
  ⟨puncturedRealCover_isOpenCover, puncturedRealCover_inter_eq_bot,
    puncturedRealCover_singleton_stabilizer_eq_bot⟩

end TrivialAndReflectionWitnesses

end PaperLib.Topology.LocallyCompact
