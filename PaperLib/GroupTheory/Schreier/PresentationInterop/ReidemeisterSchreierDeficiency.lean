/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Presentation.Tietze.Equivalence
public import TauCeti.GroupTheory.Presentation.Schreier.IndexTwo
public import PaperLib.GroupTheory.FreeGroup.SchreierRank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Defs

import PaperLib.GroupTheory.Presentation.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Schreier
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Presentation.Tietze
import TauCeti.GroupTheory.Presentation.Subgroup
import TauCeti.GroupTheory.Presentation.Schreier.Rewriting
import TauCeti.GroupTheory.Presentation.Schreier.Presentation
import TauCeti.GroupTheory.Presentation.Relator
import TauCeti.GroupTheory.PresentedGroup
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Reidemeister--Schreier Presentations, Tietze Transformations, and Presentation Deficiency

This module develops the unified theory of Tietze transformations, Reidemeister--Schreier
subgroup presentations, Schreier's subgroup rank formula, index-two parity rewriting, and
rational abelianization rank bounds for finite group presentations under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.SchreierProPInterop.tietzeAddRelatorEquiv`,
  `PaperLib.GroupTheory.SchreierProPInterop.tietzeRemoveRelatorEquiv`,
  `PaperLib.GroupTheory.SchreierProPInterop.tietzeAddGeneratorEquiv`,
  `PaperLib.GroupTheory.SchreierProPInterop.tietzeEliminateGeneratorEquiv`:
  all four elementary finite Tietze moves (`T1`--`T4`).
* `PaperLib.GroupTheory.SchreierProPInterop.indexTwoSchreierPresentationEquiv`,
  `PaperLib.GroupTheory.SchreierProPInterop.indexTwoGroupPresentationCommutatorEquiv`:
  index-two Reidemeister--Schreier parity rewriting isomorphism and commutator identification.

## Main results

* `PaperLib.GroupTheory.SchreierProPInterop.tietzeEquivalence_preserves_presentedGroup`,
  `PaperLib.GroupTheory.SchreierProPInterop.tietzeEquivalence_preserves_isFinitelyPresented`,
  `PaperLib.GroupTheory.SchreierProPInterop.tietzeEquivalence_preserves_abelianizationRank`:
  invariance of presented groups, finite presentability, abelianization, and rational
  abelianization rank under finite Tietze equivalence.
* `PaperLib.GroupTheory.SchreierProPInterop.nielsenSchreier_subgroupRank_formula`,
  `PaperLib.GroupTheory.SchreierProPInterop.finiteIndex_schreierPresentation_counts`,
  `PaperLib.GroupTheory.SchreierProPInterop.finiteIndex_schreier_deficiency_ge`:
  Nielsen--Schreier subgroup rank formulas and reduced finite-index Reidemeister--Schreier
  presentations on `1 + [G : H] * (|α| - 1)` generators and `≤ [G : H] * |R|` relators.
* `PaperLib.GroupTheory.SchreierProPInterop.indexTwo_schreierPresentation_iso`,
  `PaperLib.GroupTheory.SchreierProPInterop.indexTwo_schreier_deficiency_ge`:
  index-two Reidemeister--Schreier parity rewriting specialization and deficiency bounds.
* `PaperLib.GroupTheory.SchreierProPInterop.presentationDeficiency_le_abelianizationRank`,
  `PaperLib.GroupTheory.SchreierProPInterop.finiteIndex_abelianizationRank_ge_of_deficiency`,
  `PaperLib.GroupTheory.SchreierProPInterop.infinite_abelianization_of_finiteIndex_pos_deficiency`:
  rational abelianization rank bounds and virtual first Betti number lower bounds under
  finite-index subgroups.

## References

* O. Schreier, *Die Untergruppen der freien Gruppen*, Abh. Math. Sem. Univ. Hamburg 5 (1927),
  161–183, DOI 10.1007/bf02952517.
* M. Hall Jr., *Subgroups of Finite Index in Free Groups*, Canad. J. Math. 1 (1949), 187–190,
  DOI 10.4153/cjm-1949-017-2.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer (1977),
  ISBN 3-540-07642-5.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., GTM 80, Springer (1996),
  DOI 10.1007/978-1-4419-8594-1.
-/

public section

open scoped TensorProduct

universe u

namespace PaperLib.GroupTheory.SchreierProPInterop

/-! ### Section 1: Elementary Tietze Transformations (`T1`--`T4`) and Invariance -/

section TietzeTransformations

/-- Elementary Tietze move `T1`: adjoining a consequence relator `r` with
`PresentedGroup.mk R r = 1` yields an explicit isomorphism
`PresentedGroup R ≃* PresentedGroup (insert r R)`. -/
noncomputable def tietzeAddRelatorEquiv {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr : PresentedGroup.mk R r = 1) :
    PresentedGroup R ≃* PresentedGroup (insert r R) :=
  PresentedGroup.adjoinConsequence hr

/-- Definitional unfolding of `tietzeAddRelatorEquiv`. -/
theorem tietzeAddRelatorEquiv_def {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr : PresentedGroup.mk R r = 1) :
    tietzeAddRelatorEquiv R r hr = PresentedGroup.adjoinConsequence hr := by
  rw [tietzeAddRelatorEquiv]

/-- Evaluation of `tietzeAddRelatorEquiv` on `PresentedGroup.mk R w`. -/
@[simp]
theorem tietzeAddRelatorEquiv_mk {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr : PresentedGroup.mk R r = 1) (w : FreeGroup α) :
    tietzeAddRelatorEquiv R r hr (PresentedGroup.mk R w) = PresentedGroup.mk (insert r R) w := by
  rw [tietzeAddRelatorEquiv, PresentedGroup.adjoinConsequence_mk]

/-- Evaluation of `tietzeAddRelatorEquiv` on generators `PresentedGroup.of a`. -/
@[simp]
theorem tietzeAddRelatorEquiv_of {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr : PresentedGroup.mk R r = 1) (a : α) :
    tietzeAddRelatorEquiv R r hr (PresentedGroup.of a) = PresentedGroup.of a := by
  rw [tietzeAddRelatorEquiv, PresentedGroup.adjoinConsequence_of]

/-- Inverse evaluation of `tietzeAddRelatorEquiv` on `PresentedGroup.mk (insert r R) w`. -/
@[simp]
theorem tietzeAddRelatorEquiv_symm_mk {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr : PresentedGroup.mk R r = 1) (w : FreeGroup α) :
    (tietzeAddRelatorEquiv R r hr).symm (PresentedGroup.mk (insert r R) w) =
      PresentedGroup.mk R w := by
  rw [tietzeAddRelatorEquiv, PresentedGroup.adjoinConsequence_symm_mk]

/-- Inverse evaluation of `tietzeAddRelatorEquiv` on generators `PresentedGroup.of a`. -/
@[simp]
theorem tietzeAddRelatorEquiv_symm_of {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr : PresentedGroup.mk R r = 1) (a : α) :
    (tietzeAddRelatorEquiv R r hr).symm (PresentedGroup.of a) = PresentedGroup.of a := by
  rw [tietzeAddRelatorEquiv, PresentedGroup.adjoinConsequence_symm_of]

/-- Elementary Tietze move `T1` induces `PresentedGroup.IsFiniteTietzeEquiv R (insert r R)`. -/
theorem tietzeAddRelator_isFiniteTietzeEquiv {α : Type*} (R : Set (FreeGroup α))
    (r : FreeGroup α) (hr : PresentedGroup.mk R r = 1) :
    PresentedGroup.IsFiniteTietzeEquiv R (insert r R) := by
  have hstep := PresentedGroup.IsFiniteTietzeEquiv.adjoinConsequences (R := R) (S := {r})
    (Set.finite_singleton r) fun s hs ↦ by rwa [Set.mem_singleton_iff.mp hs]
  rwa [Set.union_singleton] at hstep

/-- Elementary Tietze move `T2`: removing a redundant relator `r ∈ R` that already vanishes in
`PresentedGroup (R \ {r})` yields an explicit isomorphism
`PresentedGroup R ≃* PresentedGroup (R \ {r})`. -/
noncomputable def tietzeRemoveRelatorEquiv {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr_mem : r ∈ R) (hr : PresentedGroup.mk (R \ {r}) r = 1) :
    PresentedGroup R ≃* PresentedGroup (R \ {r}) :=
  PresentedGroup.equivOfNormalClosureEq <| by
    have hins : insert r (R \ {r}) = R := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hr_mem]
    have hnc : Subgroup.normalClosure (insert r (R \ {r})) = Subgroup.normalClosure (R \ {r}) := by
      rw [← Set.union_singleton]
      exact PresentedGroup.normalClosure_union_eq_left_iff.mpr fun s hs ↦ by
        rwa [Set.mem_singleton_iff.mp hs]
    conv_lhs => rw [← hins, hnc]

/-- Definitional unfolding of `tietzeRemoveRelatorEquiv`. -/
theorem tietzeRemoveRelatorEquiv_def {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr_mem : r ∈ R) (hr : PresentedGroup.mk (R \ {r}) r = 1) :
    tietzeRemoveRelatorEquiv R r hr_mem hr =
      PresentedGroup.equivOfNormalClosureEq (by
        have hins : insert r (R \ {r}) = R := by
          rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hr_mem]
        have hnc : Subgroup.normalClosure (insert r (R \ {r})) =
            Subgroup.normalClosure (R \ {r}) := by
          rw [← Set.union_singleton]
          exact PresentedGroup.normalClosure_union_eq_left_iff.mpr fun s hs ↦ by
            rwa [Set.mem_singleton_iff.mp hs]
        conv_lhs => rw [← hins, hnc]) := by
  rw [tietzeRemoveRelatorEquiv]

/-- Evaluation of `tietzeRemoveRelatorEquiv` on `PresentedGroup.mk R w`. -/
@[simp]
theorem tietzeRemoveRelatorEquiv_mk {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr_mem : r ∈ R) (hr : PresentedGroup.mk (R \ {r}) r = 1) (w : FreeGroup α) :
    tietzeRemoveRelatorEquiv R r hr_mem hr (PresentedGroup.mk R w) =
      PresentedGroup.mk (R \ {r}) w := by
  rw [tietzeRemoveRelatorEquiv, PresentedGroup.equivOfNormalClosureEq_mk]

/-- Evaluation of `tietzeRemoveRelatorEquiv` on generators `PresentedGroup.of a`. -/
@[simp]
theorem tietzeRemoveRelatorEquiv_of {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr_mem : r ∈ R) (hr : PresentedGroup.mk (R \ {r}) r = 1) (a : α) :
    tietzeRemoveRelatorEquiv R r hr_mem hr (PresentedGroup.of a) = PresentedGroup.of a :=
  tietzeRemoveRelatorEquiv_mk R r hr_mem hr (FreeGroup.of a)

/-- Inverse evaluation of `tietzeRemoveRelatorEquiv` on `PresentedGroup.mk (R \ {r}) w`. -/
@[simp]
theorem tietzeRemoveRelatorEquiv_symm_mk {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr_mem : r ∈ R) (hr : PresentedGroup.mk (R \ {r}) r = 1) (w : FreeGroup α) :
    (tietzeRemoveRelatorEquiv R r hr_mem hr).symm (PresentedGroup.mk (R \ {r}) w) =
      PresentedGroup.mk R w := by
  rw [tietzeRemoveRelatorEquiv, PresentedGroup.equivOfNormalClosureEq_symm_mk]

/-- Inverse evaluation of `tietzeRemoveRelatorEquiv` on generators `PresentedGroup.of a`. -/
@[simp]
theorem tietzeRemoveRelatorEquiv_symm_of {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)
    (hr_mem : r ∈ R) (hr : PresentedGroup.mk (R \ {r}) r = 1) (a : α) :
    (tietzeRemoveRelatorEquiv R r hr_mem hr).symm (PresentedGroup.of a) = PresentedGroup.of a :=
  tietzeRemoveRelatorEquiv_symm_mk R r hr_mem hr (FreeGroup.of a)

/-- Elementary Tietze move `T2` induces `PresentedGroup.IsFiniteTietzeEquiv R (R \ {r})`. -/
theorem tietzeRemoveRelator_isFiniteTietzeEquiv {α : Type*} (R : Set (FreeGroup α))
    (r : FreeGroup α) (hr_mem : r ∈ R) (hr : PresentedGroup.mk (R \ {r}) r = 1) :
    PresentedGroup.IsFiniteTietzeEquiv R (R \ {r}) := by
  have h1 := tietzeAddRelator_isFiniteTietzeEquiv (R \ {r}) r hr
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hr_mem] at h1
  exact h1.symm

private lemma leftInverse_lift_sumElim_map_inl {α β : Type*} (w : β → FreeGroup α) :
    Function.LeftInverse (FreeGroup.lift (Sum.elim FreeGroup.of w)) (FreeGroup.map Sum.inl) :=
  fun x ↦ DFunLike.congr_fun
    (FreeGroup.ext_hom
      ((FreeGroup.lift (Sum.elim FreeGroup.of w)).comp (FreeGroup.map Sum.inl))
      (MonoidHom.id _) fun _ ↦ by simp) x

private lemma lift_sumElim_image_map_inl {α β : Type*} (w : β → FreeGroup α)
    (R : Set (FreeGroup α)) :
    FreeGroup.lift (Sum.elim FreeGroup.of w) '' (FreeGroup.map Sum.inl '' R) = R := by
  rw [← Set.image_comp, (leftInverse_lift_sumElim_map_inl w).comp_eq_id, Set.image_id]

/-- Elementary Tietze move `T3`: adjoining a new generator `Sum.inr ()` with defining relator
`FreeGroup.of (Sum.inr ()) * (FreeGroup.map Sum.inl w)⁻¹` yields an explicit isomorphism from
`PresentedGroup R` to the augmented presentation on `α ⊕ Unit`. -/
noncomputable def tietzeAddGeneratorEquiv {α : Type*} (R : Set (FreeGroup α))
    (w : FreeGroup α) :
    PresentedGroup R ≃*
      PresentedGroup
        (Set.range (fun _ : Unit ↦
          FreeGroup.of (Sum.inr ()) * (FreeGroup.map Sum.inl w)⁻¹) ∪
          FreeGroup.map Sum.inl '' R) :=
  (PresentedGroup.equivOfNormalClosureEq
    (congrArg Subgroup.normalClosure (lift_sumElim_image_map_inl (fun _ : Unit ↦ w) R).symm)).trans
    (PresentedGroup.eliminateGenerators (fun _ : Unit ↦ w) (FreeGroup.map Sum.inl '' R)).symm

/-- Evaluation of `tietzeAddGeneratorEquiv` on an original generator `PresentedGroup.of a`. -/
@[simp]
theorem tietzeAddGeneratorEquiv_of {α : Type*} (R : Set (FreeGroup α))
    (w : FreeGroup α) (a : α) :
    tietzeAddGeneratorEquiv R w (PresentedGroup.of a) = PresentedGroup.of (Sum.inl a) := by
  rw [tietzeAddGeneratorEquiv, MulEquiv.trans_apply]
  have h1 : PresentedGroup.equivOfNormalClosureEq
      (congrArg Subgroup.normalClosure
        (lift_sumElim_image_map_inl (fun _ : Unit ↦ w) R).symm)
      (PresentedGroup.of a) = PresentedGroup.of a :=
    PresentedGroup.equivOfNormalClosureEq_mk _ (FreeGroup.of a)
  rw [h1]
  exact PresentedGroup.eliminateGenerators_symm_of
    (fun _ : Unit ↦ w) (FreeGroup.map Sum.inl '' R) a

/-- Inverse evaluation of `tietzeAddGeneratorEquiv` on an original generator `Sum.inl a`. -/
@[simp]
theorem tietzeAddGeneratorEquiv_symm_of_inl {α : Type*} (R : Set (FreeGroup α))
    (w : FreeGroup α) (a : α) :
    (tietzeAddGeneratorEquiv R w).symm (PresentedGroup.of (Sum.inl a)) =
      PresentedGroup.of a := by
  rw [tietzeAddGeneratorEquiv, MulEquiv.symm_trans_apply]
  have h1 : ((PresentedGroup.eliminateGenerators (fun _ : Unit ↦ w)
      (FreeGroup.map Sum.inl '' R)).symm).symm (PresentedGroup.of (Sum.inl a)) =
      PresentedGroup.of a :=
    PresentedGroup.eliminateGenerators_of_inl (fun _ : Unit ↦ w) (FreeGroup.map Sum.inl '' R) a
  rw [h1]
  exact PresentedGroup.equivOfNormalClosureEq_symm_mk _ (FreeGroup.of a)

/-- Inverse evaluation of `tietzeAddGeneratorEquiv` on the new generator `Sum.inr ()`. -/
@[simp]
theorem tietzeAddGeneratorEquiv_symm_of_inr {α : Type*} (R : Set (FreeGroup α))
    (w : FreeGroup α) :
    (tietzeAddGeneratorEquiv R w).symm (PresentedGroup.of (Sum.inr ())) =
      PresentedGroup.mk R w := by
  rw [tietzeAddGeneratorEquiv, MulEquiv.symm_trans_apply]
  have h1 : ((PresentedGroup.eliminateGenerators (fun _ : Unit ↦ w)
      (FreeGroup.map Sum.inl '' R)).symm).symm (PresentedGroup.of (Sum.inr ())) =
      PresentedGroup.mk (FreeGroup.lift (Sum.elim FreeGroup.of (fun _ : Unit ↦ w)) ''
        (FreeGroup.map Sum.inl '' R)) w :=
    PresentedGroup.eliminateGenerators_of_inr (fun _ : Unit ↦ w) (FreeGroup.map Sum.inl '' R) ()
  rw [h1]
  exact PresentedGroup.equivOfNormalClosureEq_symm_mk _ w

/-- Elementary Tietze move `T3` induces `PresentedGroup.IsFiniteTietzeEquiv` in any universe. -/
theorem tietzeAddGenerator_isFiniteTietzeEquiv {α : Type u} (R : Set (FreeGroup α))
    (w : FreeGroup α) :
    PresentedGroup.IsFiniteTietzeEquiv R
      (Set.range (fun _ : Unit ↦
        FreeGroup.of (Sum.inr ()) * (FreeGroup.map Sum.inl w)⁻¹) ∪
        FreeGroup.map Sum.inl '' R) := by
  let e : α ⊕ PUnit.{u + 1} ≃ α ⊕ Unit :=
    Equiv.sumCongr (Equiv.refl α) Equiv.punitEquivPUnit
  have hstep := PresentedGroup.IsFiniteTietzeEquiv.adjoinGenerators
    (β := PUnit.{u + 1}) R (fun _ ↦ w)
  have hre := PresentedGroup.IsFiniteTietzeEquiv.reindex
    (Set.range (fun _ : PUnit.{u + 1} ↦
      FreeGroup.of (Sum.inr PUnit.unit) * (FreeGroup.map Sum.inl w)⁻¹) ∪
      FreeGroup.map Sum.inl '' R) e
  have heq :
      FreeGroup.freeGroupCongr e ''
        (Set.range (fun _ : PUnit.{u + 1} ↦
          FreeGroup.of (Sum.inr PUnit.unit) * (FreeGroup.map Sum.inl w)⁻¹) ∪
          FreeGroup.map Sum.inl '' R) =
      Set.range (fun _ : Unit ↦
        FreeGroup.of (Sum.inr ()) * (FreeGroup.map Sum.inl w)⁻¹) ∪
        FreeGroup.map Sum.inl '' R := by
    have hcomp :
        (FreeGroup.freeGroupCongr e : FreeGroup (α ⊕ PUnit.{u + 1}) →* FreeGroup (α ⊕ Unit)).comp
          (FreeGroup.map (Sum.inl : α → α ⊕ PUnit.{u + 1})) =
        FreeGroup.map (Sum.inl : α → α ⊕ Unit) :=
      FreeGroup.ext_hom _ _ fun a ↦ by simp [e]
    ext x
    simp only [Set.mem_image, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨y, ⟨_, rfl⟩ | ⟨r, hr, rfl⟩, rfl⟩
      · left
        refine ⟨(), ?_⟩
        rw [map_mul, map_inv]
        have hw := DFunLike.congr_fun hcomp w
        simpa [e] using congrArg (fun t ↦ FreeGroup.of (Sum.inr ()) * t⁻¹) hw.symm
      · right
        exact ⟨r, hr, (DFunLike.congr_fun hcomp r).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨r, hr, rfl⟩)
      · refine ⟨FreeGroup.of (Sum.inr PUnit.unit) * (FreeGroup.map Sum.inl w)⁻¹,
          Or.inl ⟨PUnit.unit, rfl⟩, ?_⟩
        rw [map_mul, map_inv]
        have hw := DFunLike.congr_fun hcomp w
        simpa [e] using congrArg (fun t ↦ FreeGroup.of (Sum.inr ()) * t⁻¹) hw
      · exact ⟨FreeGroup.map Sum.inl r, Or.inr ⟨r, hr, rfl⟩, DFunLike.congr_fun hcomp r⟩
  rw [heq] at hre
  exact hstep.trans hre

/-- Elementary Tietze move `T4`: eliminating a family `β` of auxiliary generators with defining
words `w : β → FreeGroup α` via `PresentedGroup.eliminateGenerators` yields an explicit
isomorphism. -/
noncomputable def tietzeEliminateGeneratorEquiv {α β : Type*} (w : β → FreeGroup α)
    (R : Set (FreeGroup (α ⊕ β))) :
    PresentedGroup
      (Set.range (fun b ↦ FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (w b))⁻¹) ∪ R) ≃*
    PresentedGroup (FreeGroup.lift (Sum.elim FreeGroup.of w) '' R) :=
  PresentedGroup.eliminateGenerators w R

/-- Evaluation of `tietzeEliminateGeneratorEquiv` on a retained generator `Sum.inl a`. -/
@[simp]
theorem tietzeEliminateGeneratorEquiv_of_inl {α β : Type*} (w : β → FreeGroup α)
    (R : Set (FreeGroup (α ⊕ β))) (a : α) :
    tietzeEliminateGeneratorEquiv w R (PresentedGroup.of (Sum.inl a)) = PresentedGroup.of a :=
  PresentedGroup.eliminateGenerators_of_inl w R a

/-- Evaluation of `tietzeEliminateGeneratorEquiv` on an eliminated generator `Sum.inr b`. -/
@[simp]
theorem tietzeEliminateGeneratorEquiv_of_inr {α β : Type*} (w : β → FreeGroup α)
    (R : Set (FreeGroup (α ⊕ β))) (b : β) :
    tietzeEliminateGeneratorEquiv w R (PresentedGroup.of (Sum.inr b)) =
      PresentedGroup.mk (FreeGroup.lift (Sum.elim FreeGroup.of w) '' R) (w b) :=
  PresentedGroup.eliminateGenerators_of_inr w R b

/-- Inverse evaluation of `tietzeEliminateGeneratorEquiv` on a retained generator `a`. -/
@[simp]
theorem tietzeEliminateGeneratorEquiv_symm_of {α β : Type*} (w : β → FreeGroup α)
    (R : Set (FreeGroup (α ⊕ β))) (a : α) :
    (tietzeEliminateGeneratorEquiv w R).symm (PresentedGroup.of a) =
      PresentedGroup.of (Sum.inl a) :=
  PresentedGroup.eliminateGenerators_symm_of w R a

/-- Elementary Tietze move `T4` induces `PresentedGroup.IsFiniteTietzeEquiv` whenever `β` is
finite and every relator in `R` uses only retained generators. -/
theorem tietzeEliminateGenerator_isFiniteTietzeEquiv {α β : Type u} [Finite β]
    (w : β → FreeGroup α) (R₀ : Set (FreeGroup α)) :
    PresentedGroup.IsFiniteTietzeEquiv
      (Set.range (fun b ↦ FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (w b))⁻¹) ∪
        FreeGroup.map Sum.inl '' R₀)
      R₀ :=
  (PresentedGroup.IsFiniteTietzeEquiv.adjoinGenerators R₀ w).symm

/-- Relator-level bridge: prepending a `TauCeti.Relator α` whose `toFreeGroup` evaluates to `1` in
`PresentedGroup (TauCeti.Relator.relatorSet l)` induces `PresentedGroup.IsFiniteTietzeEquiv`. -/
theorem relatorSet_tietzeEquiv_cons {α : Type*} (r : TauCeti.Relator α)
    (l : List (TauCeti.Relator α))
    (hr : PresentedGroup.mk (TauCeti.Relator.relatorSet l) r.toFreeGroup = 1) :
    PresentedGroup.IsFiniteTietzeEquiv
      (TauCeti.Relator.relatorSet l) (TauCeti.Relator.relatorSet (r :: l)) := by
  have heq : TauCeti.Relator.relatorSet (r :: l) =
      insert r.toFreeGroup (TauCeti.Relator.relatorSet l) := by
    ext x
    simp only [TauCeti.Relator.mem_relatorSet, List.mem_cons, Set.mem_insert_iff]
    constructor
    · rintro ⟨t, rfl | ht, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, ht, rfl⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨r, Or.inl rfl, rfl⟩
      · exact ⟨t, Or.inr ht, rfl⟩
  rw [heq]
  exact tietzeAddRelator_isFiniteTietzeEquiv (TauCeti.Relator.relatorSet l) r.toFreeGroup hr

/-- Explicit isomorphism induced by prepending a consequence `TauCeti.Relator α`. -/
noncomputable def relatorSetConsMulEquiv {α : Type*} (r : TauCeti.Relator α)
    (l : List (TauCeti.Relator α))
    (hr : PresentedGroup.mk (TauCeti.Relator.relatorSet l) r.toFreeGroup = 1) :
    PresentedGroup (TauCeti.Relator.relatorSet l) ≃*
      PresentedGroup (TauCeti.Relator.relatorSet (r :: l)) :=
  PresentedGroup.equivOfNormalClosureEq <| by
    have heq : TauCeti.Relator.relatorSet (r :: l) =
        insert r.toFreeGroup (TauCeti.Relator.relatorSet l) := by
      ext x
      simp only [TauCeti.Relator.mem_relatorSet, List.mem_cons, Set.mem_insert_iff]
      exact ⟨fun ⟨t, hmem, ht⟩ ↦ hmem.elim (fun h ↦ Or.inl (ht ▸ congrArg _ h))
          (fun h ↦ Or.inr ⟨t, h, ht⟩),
        fun h ↦ h.elim (fun h ↦ ⟨r, Or.inl rfl, h.symm⟩)
          (fun ⟨t, ht, h⟩ ↦ ⟨t, Or.inr ht, h⟩)⟩
    rw [heq, ← Set.union_singleton]
    exact (PresentedGroup.normalClosure_union_eq_left_iff.mpr fun s hs ↦ by
      rwa [Set.mem_singleton_iff.mp hs]).symm

private lemma freeGroupCongr_eq_map {α β : Type*} (e : α ≃ β) :
    (FreeGroup.freeGroupCongr e : FreeGroup α →* FreeGroup β) = FreeGroup.map e :=
  FreeGroup.ext_hom _ _ fun a ↦ by simp

/-- Reindexing a list of `TauCeti.Relator α` along `e : α ≃ β` induces an explicit `MulEquiv` on
presented groups. -/
noncomputable def relatorSetMapMulEquiv {α β : Type*} (e : α ≃ β)
    (l : List (TauCeti.Relator α)) :
    PresentedGroup (TauCeti.Relator.relatorSet l) ≃*
      PresentedGroup (TauCeti.Relator.relatorSet (l.map (TauCeti.Relator.map e))) :=
  (PresentedGroup.equivPresentedGroup (TauCeti.Relator.relatorSet l) e).trans
    (PresentedGroup.equivOfNormalClosureEq <| congrArg Subgroup.normalClosure <| by
      ext x
      simp only [Set.mem_image, TauCeti.Relator.mem_relatorSet, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨t.map e, ⟨t, ht, rfl⟩, ?_⟩
        rw [TauCeti.Relator.toFreeGroup_map]
        exact (DFunLike.congr_fun (freeGroupCongr_eq_map e) t.toFreeGroup).symm
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨t.toFreeGroup, ⟨t, ht, rfl⟩, ?_⟩
        rw [TauCeti.Relator.toFreeGroup_map]
        exact DFunLike.congr_fun (freeGroupCongr_eq_map e) t.toFreeGroup)

/-- Reindexing a list of `TauCeti.Relator α` along `e : α ≃ β` induces
`PresentedGroup.IsFiniteTietzeEquiv`. -/
theorem relatorSet_map_tietzeEquiv {α β : Type u} (e : α ≃ β)
    (l : List (TauCeti.Relator α)) :
    PresentedGroup.IsFiniteTietzeEquiv
      (TauCeti.Relator.relatorSet l)
      (TauCeti.Relator.relatorSet (l.map (TauCeti.Relator.map e))) := by
  have heq : FreeGroup.freeGroupCongr e '' TauCeti.Relator.relatorSet l =
      TauCeti.Relator.relatorSet (l.map (TauCeti.Relator.map e)) := by
    ext x
    simp only [Set.mem_image, TauCeti.Relator.mem_relatorSet, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t.map e, ⟨t, ht, rfl⟩, ?_⟩
      rw [TauCeti.Relator.toFreeGroup_map]
      exact (DFunLike.congr_fun (freeGroupCongr_eq_map e) t.toFreeGroup).symm
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t.toFreeGroup, ⟨t, ht, rfl⟩, ?_⟩
      rw [TauCeti.Relator.toFreeGroup_map]
      exact DFunLike.congr_fun (freeGroupCongr_eq_map e) t.toFreeGroup
  rw [← heq]
  exact PresentedGroup.IsFiniteTietzeEquiv.reindex (TauCeti.Relator.relatorSet l) e

/-- **Headline Theorem (Tietze Equivalence Soundness)**: any two presentations related by
`PresentedGroup.IsFiniteTietzeEquiv R S` present isomorphic groups. -/
theorem tietzeEquivalence_preserves_presentedGroup {α β : Type u}
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)}
    (h : PresentedGroup.IsFiniteTietzeEquiv R S) :
    Nonempty (PresentedGroup R ≃* PresentedGroup S) :=
  h.nonempty_mulEquiv

/-- For finite presentations `(α, R)` and `(β, S)`, finite Tietze equivalence is equivalent to
existence of a group isomorphism `PresentedGroup R ≃* PresentedGroup S`. -/
theorem tietzeEquivalence_iff_nonempty_mulEquiv {α β : Type u} [Finite α] [Finite β]
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)} (hR : R.Finite) (hS : S.Finite) :
    PresentedGroup.IsFiniteTietzeEquiv R S ↔ Nonempty (PresentedGroup R ≃* PresentedGroup S) :=
  PresentedGroup.isFiniteTietzeEquiv_iff_nonempty_mulEquiv hR hS

/-- Two `TauCeti.GroupPresentation` structures have isomorphic presented groups if and only if
their relator sets are finite-Tietze equivalent. -/
theorem groupPresentation_tietzeEquiv_iff_nonempty_mulEquiv (P Q : TauCeti.GroupPresentation) :
    PresentedGroup.IsFiniteTietzeEquiv P.relatorSet Q.relatorSet ↔
      Nonempty (P.Group ≃* Q.Group) :=
  PresentedGroup.isFiniteTietzeEquiv_iff_nonempty_mulEquiv
    P.finite_relatorSet Q.finite_relatorSet

/-- Finite Tietze equivalence preserves `Group.IsFinitelyPresented` in both directions. -/
theorem tietzeEquivalence_preserves_isFinitelyPresented {α β : Type u}
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)}
    (h : PresentedGroup.IsFiniteTietzeEquiv R S) :
    Group.IsFinitelyPresented (PresentedGroup R) ↔
      Group.IsFinitelyPresented (PresentedGroup S) := by
  obtain ⟨e⟩ := tietzeEquivalence_preserves_presentedGroup h
  exact ⟨fun _ ↦ Group.IsFinitelyPresented.equiv e,
    fun _ ↦ Group.IsFinitelyPresented.equiv e.symm⟩

/-- Finite Tietze equivalence preserves abelianization up to group isomorphism. -/
theorem tietzeEquivalence_preserves_abelianization {α β : Type u}
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)}
    (h : PresentedGroup.IsFiniteTietzeEquiv R S) :
    Nonempty (Group.Abelianization (PresentedGroup R) ≃*
      Group.Abelianization (PresentedGroup S)) := by
  obtain ⟨e⟩ := tietzeEquivalence_preserves_presentedGroup h
  exact ⟨e.abelianizationCongr⟩

/-- Finite Tietze equivalence preserves the rational abelianization rank
`Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup ·)))`. -/
theorem tietzeEquivalence_preserves_abelianizationRank {α β : Type u}
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)}
    (h : PresentedGroup.IsFiniteTietzeEquiv R S) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) =
      Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup S))) := by
  obtain ⟨e⟩ := tietzeEquivalence_preserves_presentedGroup h
  let eZ : Additive (Group.Abelianization (PresentedGroup R)) ≃ₗ[ℤ]
      Additive (Group.Abelianization (PresentedGroup S)) :=
    e.abelianizationCongr.toAdditive.toIntLinearEquiv
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ).finrank_eq

end TietzeTransformations

/-! ### Section 2: Nielsen--Schreier Rank Formula & Reidemeister--Schreier Presentations -/

section NielsenSchreierAndSubgroupPresentations

/-- **Headline Theorem (Nielsen--Schreier Subgroup Rank Formula)**: for any finitely generated
free group `G` and finite-index subgroup `H : Subgroup G`, `H` is a finitely generated free group
satisfying `Group.rank H + H.index = H.index * Group.rank G + 1`. -/
theorem nielsenSchreier_subgroupRank_formula {G : Type*} [Group G] [IsFreeGroup G] [Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] :
    IsFreeGroup H ∧ Group.FG H ∧ Group.rank H + H.index = H.index * Group.rank G + 1 :=
  ⟨inferInstance, inferInstance, IsFreeGroup.rank_subgroup_add_index_eq H⟩

/-- Positive-rank natural-number form of the Nielsen--Schreier formula: when `1 ≤ Group.rank G`,
`Group.rank H = 1 + H.index * (Group.rank G - 1)`. -/
theorem nielsenSchreier_subgroupRank_eq_one_add {G : Type*} [Group G] [IsFreeGroup G] [Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] (hG : 1 ≤ Group.rank G) :
    Group.rank H = 1 + H.index * (Group.rank G - 1) := by
  rw [IsFreeGroup.rank_subgroup_eq_of_pos H hG, Group.reducedRank_def, add_comm]

/-- Specialization of the Nielsen--Schreier rank formula to `FreeGroup (Fin d)` for `1 ≤ d`:
`Group.rank H = 1 + H.index * (d - 1)`. -/
theorem nielsenSchreier_freeGroup_fin_rank {d : ℕ} (hd : 1 ≤ d)
    (H : Subgroup (FreeGroup (Fin d))) [H.FiniteIndex] :
    Group.rank H = 1 + H.index * (d - 1) := by
  have hG : 1 ≤ Group.rank (FreeGroup (Fin d)) := by
    rwa [FreeGroup.rank_eq_card, Nat.card_fin]
  rw [nielsenSchreier_subgroupRank_eq_one_add H hG, FreeGroup.rank_eq_card, Nat.card_fin]

/-- Integer Euler-characteristic scaling for finite-index subgroups of finitely generated free
groups: `(Group.rank H : ℤ) - 1 = (H.index : ℤ) * ((Group.rank G : ℤ) - 1)`. -/
theorem nielsenSchreier_reducedRankInt_eq {G : Type*} [Group G] [IsFreeGroup G] [Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] :
    (Group.rank H : ℤ) - 1 = (H.index : ℤ) * ((Group.rank G : ℤ) - 1) := by
  simpa only [Group.reducedRankInt_def] using IsFreeGroup.reducedRankInt_subgroup_eq H

/-- Bridge to PaperLib's `Subgroup.isFinitelyPresented_of_finiteIndex`: every finite-index
subgroup of a finitely presented group is finitely presented. -/
theorem finiteIndex_subgroup_isFinitelyPresented {G : Type*} [Group G]
    [Group.IsFinitelyPresented G] (H : Subgroup G) [H.FiniteIndex] :
    Group.IsFinitelyPresented H :=
  Subgroup.isFinitelyPresented_of_finiteIndex H

/-- Unreduced Reidemeister--Schreier coset presentation for a finite presentation
`G = PresentedGroup (FreeGroup.mk '' W)` (`[Finite α]`, `hW : W.Finite`) and finite-index subgroup
`H : Subgroup G`: gives an explicit isomorphism from a presented group on the finite alphabet
`(G ⧸ H) × α` to `H`, exact generator count `H.index * Nat.card α`, and relator bound
`≤ H.index * W.ncard + H.index`. -/
theorem unreduced_schreierCosetPresentation_counts {α : Type*} [Finite α]
    {W : Set (TauCeti.PresentationWord α)} (hW : W.Finite)
    (H : Subgroup (PresentedGroup (FreeGroup.mk '' W))) [H.FiniteIndex]
    (r : PresentedGroup (FreeGroup.mk '' W) ⧸ H → TauCeti.PresentationWord α)
    (hr : ∀ q : PresentedGroup (FreeGroup.mk '' W) ⧸ H,
      (PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk (r q)))⁻¹ •
        QuotientGroup.mk (s := H) 1 = q)
    (hb : PresentedGroup.mk (FreeGroup.mk '' W)
      (FreeGroup.mk (r (QuotientGroup.mk (s := H) 1))) = 1) :
    let G := PresentedGroup (FreeGroup.mk '' W)
    ∃ (R_H : Set (FreeGroup ((G ⧸ H) × α))),
      Nonempty (PresentedGroup R_H ≃* H) ∧
      Finite ((G ⧸ H) × α) ∧
      Nat.card ((G ⧸ H) × α) = H.index * Nat.card α ∧
      R_H.Finite ∧
      R_H.ncard ≤ H.index * W.ncard + H.index := by
  classical
  intro G
  let σ := TauCeti.Schreier.actionPerm (Q := G ⧸ H) (PresentedGroup.of : α → G)
  let R_H := TauCeti.Schreier.stabilizerRelators σ W (QuotientGroup.mk (s := H) 1) r
  have hfinQ : Finite (G ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  have hfinProd : Finite ((G ⧸ H) × α) := inferInstance
  have hcardQ : Nat.card (G ⧸ H) = H.index := rfl
  have hgen : Nat.card ((G ⧸ H) × α) = H.index * Nat.card α := by
    rw [Nat.card_prod, hcardQ]
  have hfinW : Finite W := hW.to_subtype
  let f₁ : (G ⧸ H) × W → FreeGroup ((G ⧸ H) × α) :=
    fun p ↦ FreeGroup.mk (TauCeti.Schreier.rewrite σ p.1 p.2.1)
  let f₂ : (G ⧸ H) → FreeGroup ((G ⧸ H) × α) :=
    fun q ↦ FreeGroup.mk (TauCeti.Schreier.rewrite σ (QuotientGroup.mk (s := H) 1) (r q))
  have hR_eq : R_H = Set.range f₁ ∪ Set.range f₂ := by
    ext v
    rw [TauCeti.Schreier.mem_stabilizerRelators, Set.mem_union, Set.mem_range, Set.mem_range]
    exact ⟨fun h ↦ h.elim (fun ⟨q, w, hw, hv⟩ ↦ Or.inl ⟨(q, ⟨w, hw⟩), hv⟩)
        (fun ⟨q, hv⟩ ↦ Or.inr ⟨q, hv⟩),
      fun h ↦ h.elim (fun ⟨⟨q, ⟨w, hw⟩⟩, hv⟩ ↦ Or.inl ⟨q, w, hw, hv⟩)
        (fun ⟨q, hv⟩ ↦ Or.inr ⟨q, hv⟩)⟩
  have hfinR : R_H.Finite := hR_eq ▸ (Set.finite_range f₁).union (Set.finite_range f₂)
  have hncardR : R_H.ncard ≤ H.index * W.ncard + H.index := by
    rw [hR_eq]
    calc (Set.range f₁ ∪ Set.range f₂).ncard
      _ ≤ (Set.range f₁).ncard + (Set.range f₂).ncard := Set.ncard_union_le _ _
      _ ≤ Nat.card ((G ⧸ H) × W) + Nat.card (G ⧸ H) :=
        Nat.add_le_add (Finite.card_range_le f₁) (Finite.card_range_le f₂)
      _ = H.index * W.ncard + H.index := by
        rw [Nat.card_prod, hcardQ, Nat.card_coe_set_eq W]
  exact ⟨R_H, ⟨H.schreierCosetEquiv r hr hb⟩, hfinProd, hgen, hfinR, hncardR⟩

/-- **Reduced Finite-Index Reidemeister--Schreier Presentation**: for any finitely presented group
`G = PresentedGroup R` (`[Finite α]`, `hR : R.Finite`) and finite-index subgroup `H : Subgroup G`,
there exists a reduced presentation of `H` on `Fin r_H` generators and a finite relator set
`S_H : Set (FreeGroup (Fin r_H))` satisfying:
1. `PresentedGroup S_H ≃* H`,
2. `r_H + H.index = H.index * Nat.card α + 1` (so `r_H = 1 + H.index * (Nat.card α - 1)` when
   `1 ≤ Nat.card α`), and
3. `S_H.Finite ∧ S_H.ncard ≤ H.index * R.ncard`. -/
theorem finiteIndex_schreierPresentation_counts {α : Type*} [Finite α]
    (R : Set (FreeGroup α)) (hR : R.Finite)
    (H : Subgroup (PresentedGroup R)) [H.FiniteIndex] :
    ∃ (r_H : ℕ) (S_H : Set (FreeGroup (Fin r_H))),
      Nonempty (PresentedGroup S_H ≃* H) ∧
      r_H + H.index = H.index * Nat.card α + 1 ∧
      (1 ≤ Nat.card α → r_H = 1 + H.index * (Nat.card α - 1)) ∧
      S_H.Finite ∧
      S_H.ncard ≤ H.index * R.ncard := by
  classical
  let K : Subgroup (FreeGroup α) := H.comap (PresentedGroup.mk R)
  have hK_idx : K.index = H.index :=
    Subgroup.index_comap_of_surjective (H := H) (PresentedGroup.mk_surjective R)
  have hK_fin : K.FiniteIndex := ⟨hK_idx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  have hK_rank : Group.rank K + H.index = H.index * Nat.card α + 1 := by
    have h := IsFreeGroup.rank_subgroup_add_index_eq K
    rwa [hK_idx, FreeGroup.rank_eq_card α] at h
  have hK_rank_pos : 1 ≤ Nat.card α → Group.rank K = 1 + H.index * (Nat.card α - 1) := by
    intro hα
    have h1 : 1 ≤ Group.rank (FreeGroup α) := by rwa [FreeGroup.rank_eq_card α]
    have h := IsFreeGroup.rank_subgroup_eq_of_pos K h1
    rw [hK_idx, FreeGroup.reducedRank_eq_card_sub_one α, add_comm] at h
    exact h
  let r_K : ℕ := Group.rank K
  have hgen_fin : Finite (IsFreeGroup.Generators K) := IsFreeGroup.finite_generators
  have hgen_card : Nat.card (IsFreeGroup.Generators K) = r_K :=
    (IsFreeGroup.rank_eq_card_generators K).symm
  let eGen : IsFreeGroup.Generators K ≃ Fin r_K := Finite.equivFinOfCardEq hgen_card
  let e : FreeGroup (Fin r_K) ≃* K :=
    (FreeGroup.freeGroupCongr eGen.symm).trans (IsFreeGroup.mulEquiv K)
  obtain ⟨T, hKT, _⟩ := Subgroup.exists_isComplement_right K (1 : FreeGroup α)
  have hT_fin : T.Finite := hKT.finite_right
  have hT_ncard : T.ncard = H.index := by rw [hKT.ncard_right, hK_idx]
  have hT_cov : ∀ g : FreeGroup α, ∃ h : K, ∃ t ∈ T, (h : FreeGroup α) * t = g := by
    intro g
    obtain ⟨⟨⟨h, hh⟩, ⟨t, ht⟩⟩, hmul, -⟩ := hKT.existsUnique g
    exact ⟨⟨h, hh⟩, t, ht, hmul⟩
  let S_H : Set (FreeGroup (Fin r_K)) := PresentedGroup.subgroupRelators R K e T
  have heq_pres : PresentedGroup S_H ≃* H := H.presentationEquiv e T hT_cov
  have hT_sub : Finite T := hT_fin.to_subtype
  have hR_sub : Finite R := hR.to_subtype
  let φ : T × R → FreeGroup (Fin r_K) :=
    fun p ↦ e.symm ⟨(p.1 : FreeGroup α) * (p.2 : FreeGroup α) * (p.1 : FreeGroup α)⁻¹, by
      change PresentedGroup.mk R
        ((p.1 : FreeGroup α) * (p.2 : FreeGroup α) * (p.1 : FreeGroup α)⁻¹) ∈ H
      rw [map_mul, map_mul, map_inv, PresentedGroup.one_of_mem p.2.2, mul_one, mul_inv_cancel]
      exact H.one_mem⟩
  have hSH_sub : S_H ⊆ Set.range φ := by
    intro w hw
    rw [PresentedGroup.mem_subgroupRelators] at hw
    obtain ⟨t, ht, r, hr, htr⟩ := hw
    refine ⟨(⟨t, ht⟩, ⟨r, hr⟩), ?_⟩
    apply e.injective
    apply Subtype.ext
    simp only [φ, MulEquiv.apply_symm_apply]
    exact htr
  have hSH_fin : S_H.Finite := (Set.finite_range φ).subset hSH_sub
  have hSH_ncard : S_H.ncard ≤ H.index * R.ncard := by
    calc S_H.ncard
      _ ≤ (Set.range φ).ncard := Set.ncard_le_ncard hSH_sub (Set.finite_range φ)
      _ ≤ Nat.card (T × R) := Finite.card_range_le φ
      _ = T.ncard * R.ncard := by rw [Nat.card_prod, Nat.card_coe_set_eq T, Nat.card_coe_set_eq R]
      _ = H.index * R.ncard := by rw [hT_ncard]
  exact ⟨r_K, S_H, ⟨heq_pres⟩, hK_rank, hK_rank_pos, hSH_fin, hSH_ncard⟩

/-- **Schreier Deficiency Scaling Inequality**: for any finite presentation `G = PresentedGroup R`
(`1 ≤ Nat.card α`, `hR : R.Finite`) and finite-index subgroup `H : Subgroup G`, the reduced
Reidemeister--Schreier presentation `(Fin r_H, S_H)` satisfies
`1 + (H.index : ℤ) * (((Nat.card α : ℤ) - (R.ncard : ℤ)) - 1) ≤ (r_H : ℤ) - (S_H.ncard : ℤ)`. -/
theorem finiteIndex_schreier_deficiency_ge {α : Type*} [Finite α] (hα : 1 ≤ Nat.card α)
    (R : Set (FreeGroup α)) (hR : R.Finite)
    (H : Subgroup (PresentedGroup R)) [H.FiniteIndex] :
    ∃ (r_H : ℕ) (S_H : Set (FreeGroup (Fin r_H))),
      S_H.Finite ∧
      Nonempty (PresentedGroup S_H ≃* H) ∧
      1 + (H.index : ℤ) * (((Nat.card α : ℤ) - (R.ncard : ℤ)) - 1) ≤
        (r_H : ℤ) - (S_H.ncard : ℤ) := by
  obtain ⟨r_H, S_H, ⟨e⟩, -, hr_eq, hSH_fin, hSH_card⟩ :=
    finiteIndex_schreierPresentation_counts R hR H
  refine ⟨r_H, S_H, hSH_fin, ⟨e⟩, ?_⟩
  have hr_eq' : (r_H : ℤ) = 1 + (H.index : ℤ) * ((Nat.card α : ℤ) - 1) := by
    have h1 := hr_eq hα
    zify [hα] at h1
    exact h1
  have hSHz : (S_H.ncard : ℤ) ≤ (H.index : ℤ) * (R.ncard : ℤ) := by exact_mod_cast hSH_card
  rw [hr_eq']
  nlinarith

end NielsenSchreierAndSubgroupPresentations

/-! ### Section 3: Index-Two Parity Rewriting Specialization -/

section IndexTwoSpecialization

/-- Explicit isomorphism between `PresentedGroup (TauCeti.schreierRelators a e W)` and
`h.parityHom.ker` for an index-two involution source presentation. -/
noncomputable def indexTwoSchreierPresentationEquiv {α β : Type*} [DecidableEq α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) (a : α) (e : {x : α // x ≠ a} ≃ β) :
    PresentedGroup (TauCeti.schreierRelators a e W) ≃* ↥h.parityHom.ker :=
  h.mulEquivKerParityHom a e

/-- Definitional unfolding of `indexTwoSchreierPresentationEquiv`. -/
theorem indexTwoSchreierPresentationEquiv_def {α β : Type*} [DecidableEq α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) (a : α) (e : {x : α // x ≠ a} ≃ β) :
    indexTwoSchreierPresentationEquiv h a e = h.mulEquivKerParityHom a e := by
  rw [indexTwoSchreierPresentationEquiv]

/-- Evaluation of `indexTwoSchreierPresentationEquiv` on generators `PresentedGroup.of y`. -/
@[simp]
theorem coe_indexTwoSchreierPresentationEquiv_of {α β : Type*} [DecidableEq α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) (a : α) (e : {x : α // x ≠ a} ≃ β) (y : β) :
    (indexTwoSchreierPresentationEquiv h a e (PresentedGroup.of y) : PresentedGroup R) =
      PresentedGroup.of a * PresentedGroup.of (e.symm y).1 := by
  rw [indexTwoSchreierPresentationEquiv, h.coe_mulEquivKerParityHom_apply,
    h.toPresentedGroup_of]

/-- Evaluation of `indexTwoSchreierPresentationEquiv` on `TauCeti.schreierGenerator a e W x`. -/
@[simp]
theorem coe_indexTwoSchreierPresentationEquiv_schreierGenerator {α β : Type*} [DecidableEq α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) (a : α) (e : {x : α // x ≠ a} ≃ β) (x : α) :
    (indexTwoSchreierPresentationEquiv h a e (TauCeti.schreierGenerator a e W x) :
        PresentedGroup R) =
      PresentedGroup.of a * PresentedGroup.of x := by
  rw [indexTwoSchreierPresentationEquiv, h.coe_mulEquivKerParityHom_apply,
    h.toPresentedGroup_schreierGenerator]

/-- Evaluation of `indexTwoSchreierPresentationEquiv` on even-length rewritten words
`TauCeti.schreierWord a e false w`. -/
@[simp]
theorem coe_indexTwoSchreierPresentationEquiv_schreierWord {α β : Type*} [DecidableEq α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) (a : α) (e : {x : α // x ≠ a} ≃ β)
    {w : TauCeti.PresentationWord α} (hw : Even w.length) :
    (indexTwoSchreierPresentationEquiv h a e
        (PresentedGroup.mk _ (FreeGroup.mk (TauCeti.schreierWord a e false w))) :
        PresentedGroup R) =
      PresentedGroup.mk R (FreeGroup.mk w) := by
  rw [indexTwoSchreierPresentationEquiv, h.coe_mulEquivKerParityHom_apply,
    h.toPresentedGroup_mk_mk_schreierWord a e hw]

/-- **Headline Theorem (Index-Two Schreier Presentation Isomorphism)**: for an index-two
involution source presentation `h : TauCeti.IsSchreierIndexTwoSource R W`, distinguished
generator `a : α`, and bijection `e : {x : α // x ≠ a} ≃ β`, there exists an isomorphism
`φ : PresentedGroup (TauCeti.schreierRelators a e W) ≃* ↥h.parityHom.ker` sending each
generator `y : β` to `a * e.symm y` and each even-length rewritten word
`TauCeti.schreierWord a e false w` to `PresentedGroup.mk R (FreeGroup.mk w)`. -/
theorem indexTwo_schreierPresentation_iso {α β : Type*} [DecidableEq α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) (a : α) (e : {x : α // x ≠ a} ≃ β) :
    ∃ φ : PresentedGroup (TauCeti.schreierRelators a e W) ≃* ↥h.parityHom.ker,
      (∀ y : β, (φ (PresentedGroup.of y) : PresentedGroup R) =
        PresentedGroup.of a * PresentedGroup.of (e.symm y).1) ∧
      (∀ x : α, (φ (TauCeti.schreierGenerator a e W x) : PresentedGroup R) =
        PresentedGroup.of a * PresentedGroup.of x) ∧
      (∀ w : TauCeti.PresentationWord α, Even w.length →
        (φ (PresentedGroup.mk _ (FreeGroup.mk (TauCeti.schreierWord a e false w))) :
          PresentedGroup R) = PresentedGroup.mk R (FreeGroup.mk w)) :=
  ⟨indexTwoSchreierPresentationEquiv h a e,
    coe_indexTwoSchreierPresentationEquiv_of h a e,
    coe_indexTwoSchreierPresentationEquiv_schreierGenerator h a e,
    fun _ hw ↦ coe_indexTwoSchreierPresentationEquiv_schreierWord h a e hw⟩

/-- Whenever `α` is nonempty, the parity homomorphism `h.parityHom` is surjective onto
`Multiplicative (ZMod 2)`. -/
theorem indexTwo_parityHom_surjective {α : Type*} [Nonempty α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) :
    Function.Surjective h.parityHom := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro y
  rcases ZMod.intCast_surjective (Multiplicative.toAdd y) with ⟨k, hk⟩
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · refine ⟨1, ?_⟩
    rw [map_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_one, ← hk]
    exact ((ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr (Int.dvd_iff_emod_eq_zero.mpr h0)).symm
  · refine ⟨PresentedGroup.of a, ?_⟩
    rw [h.parityHom_of]
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, ← hk]
    have hk1 : ((k - 1 : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mpr
        (Int.dvd_iff_emod_eq_zero.mpr (by omega))
    rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at hk1
    exact hk1.symm

/-- Whenever `α` is nonempty, `h.parityHom.ker` has index `2` in `PresentedGroup R`. -/
theorem indexTwo_ker_parityHom_index {α : Type*} [Nonempty α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) :
    h.parityHom.ker.index = 2 := by
  rw [Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (indexTwo_parityHom_surjective h)]
  have e : (⊤ : Subgroup (Multiplicative (ZMod 2))) ≃ Multiplicative (ZMod 2) := Equiv.Set.univ _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Whenever `α` is nonempty, `h.parityHom.ker` has finite index. -/
theorem indexTwo_ker_parityHom_finiteIndex {α : Type*} [Nonempty α]
    {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) :
    h.parityHom.ker.FiniteIndex :=
  ⟨by rw [indexTwo_ker_parityHom_index h]; decide⟩

/-- When `W` is finite, `TauCeti.schreierRelators a e W` is finite. -/
theorem indexTwo_schreierRelators_finite {α β : Type*} [DecidableEq α]
    (a : α) (e : {x : α // x ≠ a} ≃ β)
    {W : Set (TauCeti.PresentationWord α)} (hW : W.Finite) :
    (TauCeti.schreierRelators a e W).Finite := by
  have hfinW : Finite W := hW.to_subtype
  let f : Bool × W → FreeGroup β :=
    fun p ↦ FreeGroup.mk (TauCeti.schreierWord a e p.1 p.2.1)
  have heq : TauCeti.schreierRelators a e W = Set.range f := by
    ext r
    rw [TauCeti.mem_schreierRelators, Set.mem_range]
    exact ⟨fun ⟨pos, w, hw, hr⟩ ↦ ⟨(pos, ⟨w, hw⟩), hr⟩,
      fun ⟨⟨pos, ⟨w, hw⟩⟩, hr⟩ ↦ ⟨pos, w, hw, hr⟩⟩
  rw [heq]
  exact Set.finite_range f

/-- When `W` is finite, `(TauCeti.schreierRelators a e W).ncard ≤ 2 * W.ncard`. -/
theorem indexTwo_schreierRelators_ncard_le {α β : Type*} [DecidableEq α]
    (a : α) (e : {x : α // x ≠ a} ≃ β)
    {W : Set (TauCeti.PresentationWord α)} (hW : W.Finite) :
    (TauCeti.schreierRelators a e W).ncard ≤ 2 * W.ncard := by
  have hfinW : Finite W := hW.to_subtype
  let f : Bool × W → FreeGroup β :=
    fun p ↦ FreeGroup.mk (TauCeti.schreierWord a e p.1 p.2.1)
  have heq : TauCeti.schreierRelators a e W = Set.range f := by
    ext r
    rw [TauCeti.mem_schreierRelators, Set.mem_range]
    exact ⟨fun ⟨pos, w, hw, hr⟩ ↦ ⟨(pos, ⟨w, hw⟩), hr⟩,
      fun ⟨⟨pos, ⟨w, hw⟩⟩, hr⟩ ↦ ⟨pos, w, hw, hr⟩⟩
  rw [heq]
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  calc (Set.range f).ncard
    _ ≤ Nat.card (Bool × W) := Finite.card_range_le f
    _ = 2 * W.ncard := by rw [Nat.card_prod, hbool, Nat.card_coe_set_eq W]

/-- Generator count identity for index-two rewriting: `Nat.card β + 1 = Nat.card α`. -/
theorem indexTwo_schreier_generatorCount {α β : Type*} [Finite α]
    (a : α) (e : {x : α // x ≠ a} ≃ β) :
    Nat.card β + 1 = Nat.card α := by
  classical
  have : Finite β := Finite.of_equiv _ e
  have h1 : Nat.card β = Nat.card {x : α // x ≠ a} := (Nat.card_congr e).symm
  have h2 : Nat.card {x : α // x ≠ a} = ({a}ᶜ : Set α).ncard := by
    rw [Set.ncard_ofPred]
    rfl
  have h3 : ({a} : Set α).ncard + ({a}ᶜ : Set α).ncard = Nat.card α :=
    Set.ncard_add_ncard_compl {a}
  rw [Set.ncard_singleton] at h3
  omega

/-- Deficiency lower bound for index-two Schreier rewriting:
`(Nat.card α : ℤ) - 1 - 2 * W.ncard ≤
  (Nat.card β : ℤ) - (TauCeti.schreierRelators a e W).ncard`. -/
theorem indexTwo_schreier_deficiency_ge {α β : Type*} [DecidableEq α] [Finite α]
    (a : α) (e : {x : α // x ≠ a} ≃ β)
    {W : Set (TauCeti.PresentationWord α)} (hW : W.Finite) :
    (Nat.card α : ℤ) - 1 - 2 * (W.ncard : ℤ) ≤
      (Nat.card β : ℤ) - ((TauCeti.schreierRelators a e W).ncard : ℤ) := by
  have hgen := indexTwo_schreier_generatorCount a e
  have hrel := indexTwo_schreierRelators_ncard_le a e hW
  omega

/-- Bridge to `TauCeti.GroupPresentation.mulEquivCommutator`: when all generators agree in the
abelianization and a `TauCeti.GroupPresentation` has matching normal closure with
`TauCeti.schreierRelators a e W`, `P.Group` is explicitly isomorphic to
`commutator (PresentedGroup R)`. -/
noncomputable def indexTwoGroupPresentationCommutatorEquiv {α : Type*} [DecidableEq α]
    (P : TauCeti.GroupPresentation) {R : Set (FreeGroup α)} {W : Set (TauCeti.PresentationWord α)}
    (h : TauCeti.IsSchreierIndexTwoSource R W) (a : α)
    (e : {x : α // x ≠ a} ≃ Fin P.generatorCount)
    (habel : ∀ x : α, Group.Abelianization.of (PresentedGroup.of x : PresentedGroup R) =
      Group.Abelianization.of (PresentedGroup.of a))
    (hrel : Subgroup.normalClosure (TauCeti.Relator.relatorSet P.transcribed) =
      Subgroup.normalClosure (TauCeti.schreierRelators a e W)) :
    P.Group ≃* ↥(commutator (PresentedGroup R)) :=
  P.mulEquivCommutator h a e habel hrel

end IndexTwoSpecialization

/-! ### Section 4: Presentation Deficiency and Rational Abelianization Rank Bounds -/

section DeficiencyAndAbelianizationRank

private noncomputable def freeGroupExponentSum {α : Type*} :
    FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun a ↦ Multiplicative.ofAdd (Finsupp.single a 1)

private lemma freeGroupExponentSum_of {α : Type*} (a : α) :
    freeGroupExponentSum (FreeGroup.of a) = Multiplicative.ofAdd (Finsupp.single a 1) := by
  rw [freeGroupExponentSum, FreeGroup.lift_apply_of]

private noncomputable def presentedGroupAbelianizationFinsuppAddEquiv {α : Type*}
    (R : Set (FreeGroup α)) :
    Additive (Group.Abelianization (PresentedGroup R)) ≃+
      (α →₀ ℤ) ⧸
        AddSubgroup.closure ((fun r ↦ Multiplicative.toAdd (freeGroupExponentSum r)) '' R) := by
  let S : Set (α →₀ ℤ) := (fun r ↦ Multiplicative.toAdd (freeGroupExponentSum r)) '' R
  let q : (α →₀ ℤ) →+ (α →₀ ℤ) ⧸ AddSubgroup.closure S := QuotientAddGroup.mk' _
  have hcomp : FreeGroup.lift (fun a ↦ Multiplicative.ofAdd (q (Finsupp.single a 1))) =
      q.toMultiplicative.comp freeGroupExponentSum :=
    FreeGroup.ext_hom _ _ fun a ↦ by simp [freeGroupExponentSum_of]
  have hrel : ∀ r ∈ R,
      FreeGroup.lift (fun a ↦ Multiplicative.ofAdd (q (Finsupp.single a 1))) r = 1 := by
    intro r hr
    rw [DFunLike.congr_fun hcomp r, MonoidHom.comp_apply]
    exact ofAdd_eq_one.mpr ((QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure ⟨r, hr, rfl⟩))
  let fwd : Additive (Group.Abelianization (PresentedGroup R)) →+
      (α →₀ ℤ) ⧸ AddSubgroup.closure S :=
    (Group.Abelianization.lift (PresentedGroup.toGroup hrel)).toAdditiveLeft
  let baseInv : (α →₀ ℤ) →+ Additive (Group.Abelianization (PresentedGroup R)) :=
    Finsupp.liftAddHom fun a ↦
      zmultiplesHom (Additive (Group.Abelianization (PresentedGroup R)))
        (Additive.ofMul (Group.Abelianization.of (PresentedGroup.of a)))
  have hbase_exp : ∀ w : FreeGroup α,
      baseInv (Multiplicative.toAdd (freeGroupExponentSum w)) =
        Additive.ofMul (Group.Abelianization.of (PresentedGroup.mk R w)) := by
    intro w
    have hhom : baseInv.toMultiplicativeLeft.comp freeGroupExponentSum =
        Group.Abelianization.of.comp (PresentedGroup.mk R) :=
      FreeGroup.ext_hom _ _ fun a ↦ by
        change Additive.toMul (baseInv (Multiplicative.toAdd
          (freeGroupExponentSum (FreeGroup.of a)))) =
          Group.Abelianization.of (PresentedGroup.of a)
        simp [baseInv, freeGroupExponentSum_of]
    exact congrArg Additive.ofMul (DFunLike.congr_fun hhom w)
  let inv : (α →₀ ℤ) ⧸ AddSubgroup.closure S →+
      Additive (Group.Abelianization (PresentedGroup R)) :=
    QuotientAddGroup.lift (AddSubgroup.closure S) baseInv <| by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, hbase_exp, PresentedGroup.one_of_mem hr,
        map_one, ofMul_one]
  refine AddMonoidHom.toAddEquiv fwd inv (AddMonoidHom.ext fun x ↦ ?_) (AddMonoidHom.ext fun x ↦ ?_)
  · obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
    have hfwd : fwd (Additive.ofMul (Group.Abelianization.of (PresentedGroup.mk R w))) =
        q (Multiplicative.toAdd (freeGroupExponentSum w)) := by
      change Multiplicative.toAdd (PresentedGroup.toGroup hrel (PresentedGroup.mk R w)) = _
      rw [PresentedGroup.toGroup_mk, DFunLike.congr_fun hcomp w]
      rfl
    change inv (fwd (Additive.ofMul (Group.Abelianization.of (PresentedGroup.mk R w)))) = _
    rw [hfwd]
    exact hbase_exp w
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (fwd.comp inv).comp q f = q f
    have hq : (fwd.comp inv).comp q = q :=
      Finsupp.addHom_ext fun a n ↦ by
        change fwd (baseInv (Finsupp.single a n)) = q (Finsupp.single a n)
        simp only [baseInv, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul]
        have h1 : fwd (Additive.ofMul (Group.Abelianization.of (PresentedGroup.of a))) =
            q (Finsupp.single a 1) := by
          change Multiplicative.toAdd (PresentedGroup.toGroup hrel (PresentedGroup.of a)) = _
          rw [PresentedGroup.toGroup.of]
          rfl
        rw [h1, ← map_zsmul, ← Finsupp.singleAddHom_apply, ← map_zsmul, zsmul_one, Int.cast_id]
        rfl
    exact DFunLike.congr_fun hq f

private lemma subsingleton_rat_tensor_of_two_smul_eq_zero {M : Type*} [AddCommGroup M]
    (h2 : ∀ m : M, (2 : ℤ) • m = 0) :
    Subsingleton (ℚ ⊗[ℤ] M) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul q m =>
    have hne : (2 : ℚ) ≠ 0 := by norm_num
    calc q ⊗ₜ[ℤ] m
      _ = ((q / 2) * 2) ⊗ₜ[ℤ] m := by rw [div_mul_cancel₀ _ hne]
      _ = (q / 2) • ((2 : ℚ) ⊗ₜ[ℤ] m) := by rw [← smul_eq_mul, TensorProduct.smul_tmul']
      _ = (q / 2) • (((2 : ℤ) • (1 : ℚ)) ⊗ₜ[ℤ] m) := by simp
      _ = (q / 2) • ((1 : ℚ) ⊗ₜ[ℤ] ((2 : ℤ) • m)) := by rw [TensorProduct.smul_tmul]
      _ = 0 := by rw [h2 m, TensorProduct.tmul_zero, smul_zero]
  | add x y ihx ihy => rw [ihx, ihy, add_zero]

private lemma subsingleton_rat_tensor_of_finite {M : Type*} [AddCommGroup M] [Finite M] :
    Subsingleton (ℚ ⊗[ℤ] M) := by
  have := Fintype.ofFinite M
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul q m =>
    let n := Fintype.card M
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hnm : n • m = 0 := card_nsmul_eq_zero
    calc q ⊗ₜ[ℤ] m
      _ = ((q / (n : ℚ)) * (n : ℚ)) ⊗ₜ[ℤ] m := by rw [div_mul_cancel₀ _ hn_ne]
      _ = (q / (n : ℚ)) • ((n : ℚ) ⊗ₜ[ℤ] m) := by rw [← smul_eq_mul, TensorProduct.smul_tmul']
      _ = (q / (n : ℚ)) • (((n : ℤ) • (1 : ℚ)) ⊗ₜ[ℤ] m) := by simp
      _ = (q / (n : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] ((n : ℤ) • m)) := by rw [TensorProduct.smul_tmul]
      _ = 0 := by rw [natCast_zsmul, hnm, TensorProduct.tmul_zero, smul_zero]
  | add x y ihx ihy => rw [ihx, ihy, add_zero]

private lemma infinite_of_pos_finrank_rat_tensor {M : Type*} [AddCommGroup M]
    (hpos : 0 < Module.finrank ℚ (ℚ ⊗[ℤ] M)) : Infinite M := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := subsingleton_rat_tensor_of_finite (M := M)
  have hzero : Module.finrank ℚ (ℚ ⊗[ℤ] M) = 0 := Module.finrank_zero_of_subsingleton
  omega

private lemma finrank_rat_quotient_finsupp_bounds {α : Type*} [Finite α] (S : Set (α →₀ ℤ)) :
    Module.finrank ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) ≤ Nat.card α ∧
      (S.Finite → (Nat.card α : ℤ) - (S.ncard : ℤ) ≤
        (Module.finrank ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) : ℤ)) := by
  classical
  have := Fintype.ofFinite α
  let N : Submodule ℤ (α →₀ ℤ) := AddSubgroup.toIntSubmodule (AddSubgroup.closure S)
  let e₁ : ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S) ≃ₗ[ℚ] ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ N) :=
    LinearEquiv.refl ℚ _
  let e₂ := TensorProduct.AlgebraTensorModule.tensorQuotientEquiv (R := ℤ) ℚ ℤ ℚ N
  let V := ℚ ⊗[ℤ] (α →₀ ℤ)
  let W : Submodule ℚ V :=
    LinearMap.range
      (TensorProduct.AlgebraTensorModule.lTensor (R := ℤ) ℚ ℚ (N.subtype.restrictScalars ℤ))
  have hV_basis : Module.Basis α ℚ V := (Finsupp.basisSingleOne (R := ℤ) (ι := α)).baseChange ℚ
  have hV_fin : Module.Finite ℚ V := Module.Finite.of_basis hV_basis
  have hV_dim : Module.finrank ℚ V = Nat.card α := by
    rw [Module.finrank_eq_card_basis hV_basis, Fintype.card_eq_nat_card]
  have hquot_dim : Module.finrank ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) +
      Module.finrank ℚ W = Nat.card α := by
    rw [e₁.finrank_eq, e₂.finrank_eq, ← hV_dim]
    exact W.finrank_quotient_add_finrank
  refine ⟨by omega, fun hS ↦ ?_⟩
  have hW_le : W ≤ Submodule.span ℚ ((fun s ↦ (1 : ℚ) ⊗ₜ[ℤ] s) '' S) := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul q n =>
      rcases n with ⟨v, hv⟩
      have hv' : v ∈ Submodule.span ℤ S := by rwa [← AddSubgroup.toIntSubmodule_closure]
      change q ⊗ₜ[ℤ] v ∈ _
      have hq : q ⊗ₜ[ℤ] v = q • ((1 : ℚ) ⊗ₜ[ℤ] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hq]
      refine Submodule.smul_mem _ q (Submodule.span_induction ?_ ?_ ?_ ?_ hv')
      · exact fun s hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩
      · simp
      · intro x y _ _ ihx ihy; rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ihx ihy
      · intro k x _ ihx
        rw [← TensorProduct.smul_tmul]
        have hk : (k • (1 : ℚ)) ⊗ₜ[ℤ] x = (k : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x) := by
          rw [TensorProduct.smul_tmul', zsmul_one, smul_eq_mul, mul_one]
        rw [hk]; exact Submodule.smul_mem _ (k : ℚ) ihx
    | add x y ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  have hW_dim : Module.finrank ℚ W ≤ S.ncard :=
    (Submodule.finrank_mono hW_le).trans
      ((finrank_span_le_ncard _ (hS.image _)).trans (Set.ncard_image_le hS))
  omega

private lemma finrank_rat_abelianization_le_card {α : Type*} [Finite α]
    (R : Set (FreeGroup α)) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) ≤
      Nat.card α := by
  let S : Set (α →₀ ℤ) := (fun r ↦ Multiplicative.toAdd (freeGroupExponentSum r)) '' R
  let eZ : Additive (Group.Abelianization (PresentedGroup R)) ≃ₗ[ℤ]
      ((α →₀ ℤ) ⧸ AddSubgroup.closure S) :=
    (presentedGroupAbelianizationFinsuppAddEquiv R).toIntLinearEquiv
  let eQ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ
  rw [eQ.finrank_eq]
  exact (finrank_rat_quotient_finsupp_bounds S).1

/-- **Headline Theorem (Presentation Deficiency Bound)**: for any finite generator alphabet `α`
and finite relator set `R : Set (FreeGroup α)`,
`(Nat.card α : ℤ) - (R.ncard : ℤ) ≤
  Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R)))`. -/
theorem presentationDeficiency_le_abelianizationRank {α : Type*} [Finite α]
    (R : Set (FreeGroup α)) (hR : R.Finite) :
    (Nat.card α : ℤ) - (R.ncard : ℤ) ≤
      (Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) : ℤ) := by
  let S : Set (α →₀ ℤ) := (fun r ↦ Multiplicative.toAdd (freeGroupExponentSum r)) '' R
  let eZ : Additive (Group.Abelianization (PresentedGroup R)) ≃ₗ[ℤ]
      ((α →₀ ℤ) ⧸ AddSubgroup.closure S) :=
    (presentedGroupAbelianizationFinsuppAddEquiv R).toIntLinearEquiv
  let eQ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ
  rw [eQ.finrank_eq]
  have hS_card : S.ncard ≤ R.ncard := Set.ncard_image_le hR
  have hge := (finrank_rat_quotient_finsupp_bounds S).2 (hR.image _)
  omega

/-- Companion bound for `TauCeti.GroupPresentation`:
`(P.generatorCount : ℤ) - (P.transcribed.length : ℤ) ≤
  Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization P.Group))`. -/
theorem groupPresentation_deficiency_le_abelianizationRank (P : TauCeti.GroupPresentation) :
    (P.generatorCount : ℤ) - (P.transcribed.length : ℤ) ≤
      (Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization P.Group)) : ℤ) := by
  classical
  have hset : P.relatorSet =
      ((P.transcribed.map TauCeti.Relator.toFreeGroup).toFinset :
        Set (FreeGroup (Fin P.generatorCount))) := by
    ext r
    simp [TauCeti.GroupPresentation.mem_relatorSet_iff]
  have hfin : P.relatorSet.Finite := hset ▸ Finset.finite_toSet _
  have hncard : P.relatorSet.ncard ≤ P.transcribed.length := by
    rw [hset, Set.ncard_coe_finset]
    calc (P.transcribed.map TauCeti.Relator.toFreeGroup).toFinset.card
      _ ≤ (P.transcribed.map TauCeti.Relator.toFreeGroup).length := List.toFinset_card_le _
      _ = P.transcribed.length := List.length_map _
  have hbound := presentationDeficiency_le_abelianizationRank P.relatorSet hfin
  rw [Nat.card_fin] at hbound
  change (P.generatorCount : ℤ) - (P.transcribed.length : ℤ) ≤
    (Module.finrank ℚ
      (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup P.relatorSet))) : ℤ)
  omega

/-- Companion bound for relator lists `l : List (TauCeti.Relator α)` over finite `α`:
`(Nat.card α : ℤ) - (l.length : ℤ) ≤
  Module.finrank ℚ
    (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup (TauCeti.Relator.relatorSet l))))`. -/
theorem relatorList_deficiency_le_abelianizationRank {α : Type*} [Finite α]
    (l : List (TauCeti.Relator α)) :
    (Nat.card α : ℤ) - (l.length : ℤ) ≤
      (Module.finrank ℚ
        (ℚ ⊗[ℤ] Additive
          (Group.Abelianization (PresentedGroup (TauCeti.Relator.relatorSet l)))) : ℤ) := by
  classical
  have hset : TauCeti.Relator.relatorSet l =
      ((l.map TauCeti.Relator.toFreeGroup).toFinset : Set (FreeGroup α)) := by
    ext r
    simp [TauCeti.Relator.mem_relatorSet]
  have hfin : (TauCeti.Relator.relatorSet l).Finite :=
    hset ▸ Finset.finite_toSet _
  have hncard : (TauCeti.Relator.relatorSet l).ncard ≤ l.length := by
    rw [hset, Set.ncard_coe_finset]
    calc (l.map TauCeti.Relator.toFreeGroup).toFinset.card
      _ ≤ (l.map TauCeti.Relator.toFreeGroup).length := List.toFinset_card_le _
      _ = l.length := List.length_map _
  have hbound := presentationDeficiency_le_abelianizationRank (TauCeti.Relator.relatorSet l) hfin
  omega

/-- Sharpness of the deficiency bound on `FreeGroup α` (`R = ∅`): the rational abelianization rank
of `PresentedGroup (∅ : Set (FreeGroup α))` equals `Nat.card α`, matching `(Nat.card α : ℤ) - 0`. -/
theorem deficiency_eq_abelianizationRank_of_empty {α : Type*} [Finite α] :
    (Nat.card α : ℤ) - ((∅ : Set (FreeGroup α)).ncard : ℤ) = (Nat.card α : ℤ) ∧
      Module.finrank ℚ
        (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup (∅ : Set (FreeGroup α))))) =
        Nat.card α := by
  have hdef : (Nat.card α : ℤ) - ((∅ : Set (FreeGroup α)).ncard : ℤ) = (Nat.card α : ℤ) := by
    rw [Set.ncard_empty, Nat.cast_zero, sub_zero]
  have hle : Module.finrank ℚ
      (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup (∅ : Set (FreeGroup α))))) ≤
      Nat.card α :=
    finrank_rat_abelianization_le_card ∅
  have hge := presentationDeficiency_le_abelianizationRank (∅ : Set (FreeGroup α)) Set.finite_empty
  rw [Set.ncard_empty, Nat.cast_zero, sub_zero] at hge
  exact ⟨hdef, by omega⟩

/-- **Virtual First Betti Number / Baumslag--Pride Deficiency Bound**: for any finite presentation
`(α, R)` (`1 ≤ Nat.card α`, `hR : R.Finite`) and finite-index subgroup
`H : Subgroup (PresentedGroup R)`,
`1 + (H.index : ℤ) * (((Nat.card α : ℤ) - (R.ncard : ℤ)) - 1) ≤
  Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization H))`. -/
theorem finiteIndex_abelianizationRank_ge_of_deficiency {α : Type*} [Finite α]
    (hα : 1 ≤ Nat.card α) (R : Set (FreeGroup α)) (hR : R.Finite)
    (H : Subgroup (PresentedGroup R)) [H.FiniteIndex] :
    1 + (H.index : ℤ) * (((Nat.card α : ℤ) - (R.ncard : ℤ)) - 1) ≤
      (Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization H)) : ℤ) := by
  obtain ⟨r_H, S_H, hSH, ⟨e⟩, hdef⟩ := finiteIndex_schreier_deficiency_ge hα R hR H
  have hbound := presentationDeficiency_le_abelianizationRank S_H hSH
  rw [Nat.card_fin] at hbound
  let eZ : Additive (Group.Abelianization (PresentedGroup S_H)) ≃ₗ[ℤ]
      Additive (Group.Abelianization H) :=
    e.abelianizationCongr.toAdditive.toIntLinearEquiv
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup S_H))) =
      Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization H)) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ).finrank_eq
  omega

/-- **Baumslag--Pride Virtual Infinite Abelianization Theorem**: if a finite presentation
`G = PresentedGroup R` has deficiency `(Nat.card α : ℤ) - (R.ncard : ℤ) ≥ 2`, then every
finite-index subgroup `H : Subgroup G` admits a finite presentation of strictly positive
deficiency, has infinite abelianization, and is therefore infinite. -/
theorem infinite_abelianization_of_finiteIndex_pos_deficiency {α : Type*} [Finite α]
    (R : Set (FreeGroup α)) (hR : R.Finite)
    (hdef : 2 ≤ (Nat.card α : ℤ) - (R.ncard : ℤ))
    (H : Subgroup (PresentedGroup R)) [H.FiniteIndex] :
    (∃ (r_H : ℕ) (S_H : Set (FreeGroup (Fin r_H))),
      S_H.Finite ∧
      Nonempty (PresentedGroup S_H ≃* H) ∧
      0 < (r_H : ℤ) - (S_H.ncard : ℤ)) ∧
    Infinite (Group.Abelianization H) ∧ Infinite H := by
  have hα : 1 ≤ Nat.card α := by omega
  obtain ⟨r_H, S_H, hSH, ⟨e⟩, hdefH⟩ := finiteIndex_schreier_deficiency_ge hα R hR H
  have hidx : (1 : ℤ) ≤ (H.index : ℤ) := Int.ofNat_le.mpr (Subgroup.index_pos (H := H))
  have hposH : 0 < (r_H : ℤ) - (S_H.ncard : ℤ) := by nlinarith
  have hrank := finiteIndex_abelianizationRank_ge_of_deficiency hα R hR H
  have hdim : 0 < Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization H)) := by nlinarith
  have hinfAdd : Infinite (Additive (Group.Abelianization H)) :=
    infinite_of_pos_finrank_rat_tensor hdim
  have hinfAbH : Infinite (Group.Abelianization H) :=
    Infinite.of_injective Additive.toMul Additive.toMul.injective
  have hinfH : Infinite H :=
    Infinite.of_surjective Group.Abelianization.of (Group.Abelianization.surjective_of H)
  exact ⟨⟨r_H, S_H, hSH, ⟨e⟩, hposH⟩, hinfAbH, hinfH⟩

end DeficiencyAndAbelianizationRank

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

/-- Concrete witness for the Nielsen--Schreier formula: `FreeGroup.evenLengthSubgroup (Fin 2)` has
index `2` and rank `3 = 1 + 2 * (2 - 1)`. -/
private theorem freeGroup_finTwo_evenLength_rank_witness :
    let H := FreeGroup.evenLengthSubgroup (Fin 2)
    Nontrivial H ∧
      H.index = 2 ∧
      Group.rank H = 3 ∧
      Group.rank H = 1 + H.index * (2 - 1) := by
  intro H
  have hidx : H.index = 2 := FreeGroup.index_evenLengthSubgroup_finTwo
  have hrank : Group.rank H = 3 := FreeGroup.rank_evenLengthSubgroup_finTwo
  have hnt : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hz : Group.rank (↥H) = 0 := Group.rank_eq_zero (G := ↥H)
    omega
  exact ⟨hnt, hidx, hrank, by rw [hidx, hrank]⟩

/-- Concrete index-two Reidemeister--Schreier witness on the infinite dihedral group
`D_∞ = ⟨s, t | s², t²⟩`: for `W = ∅`, `IsSchreierIndexTwoSource R ∅` holds,
`h.parityHom.ker.index = 2`, and the rewritten group `PresentedGroup (schreierRelators 0 e ∅)` is
isomorphic to `FreeGroup Unit` (so `h.parityHom.ker ≃* FreeGroup Unit`,
an infinite cyclic group). -/
private theorem infiniteDihedral_indexTwo_schreier_witness :
    let R : Set (FreeGroup (Fin 2)) := {FreeGroup.of (0 : Fin 2) ^ 2, FreeGroup.of (1 : Fin 2) ^ 2}
    let W : Set (TauCeti.PresentationWord (Fin 2)) := ∅
    let e : {x : Fin 2 // x ≠ 0} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨1, by decide⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          fin_cases x
          · exact False.elim (hx rfl)
          · rfl
        right_inv := fun _ ↦ rfl }
    ∃ h : TauCeti.IsSchreierIndexTwoSource R W,
      h.parityHom.ker.index = 2 ∧
      Nonempty (PresentedGroup (TauCeti.schreierRelators (0 : Fin 2) e W) ≃* FreeGroup Unit) ∧
      Nonempty (↥h.parityHom.ker ≃* FreeGroup Unit) := by
  intro R W e
  have hsq0 : (PresentedGroup.of (0 : Fin 2) : PresentedGroup R) * PresentedGroup.of 0 = 1 := by
    rw [← sq, PresentedGroup.of, ← map_pow]
    exact PresentedGroup.one_of_mem (Or.inl rfl)
  have hsq1 : (PresentedGroup.of (1 : Fin 2) : PresentedGroup R) * PresentedGroup.of 1 = 1 := by
    rw [← sq, PresentedGroup.of, ← map_pow]
    exact PresentedGroup.one_of_mem (Or.inr rfl)
  have hsrc : TauCeti.IsSchreierIndexTwoSource R W :=
    { of_mul_of := Fin.forall_fin_two.mpr ⟨hsq0, hsq1⟩
      even_length := fun _ hw ↦ False.elim hw
      mk_mk_eq_one := fun _ hw ↦ False.elim hw
      eq_mk_or_eq_of_mul_of := by
        rintro r (rfl | rfl)
        · exact Or.inr ⟨0, by rw [sq]⟩
        · exact Or.inr ⟨1, by rw [sq]⟩ }
  have hempty : TauCeti.schreierRelators (0 : Fin 2) e W = ∅ := by
    ext r
    simp [TauCeti.mem_schreierRelators, W]
  have eFree : PresentedGroup (TauCeti.schreierRelators (0 : Fin 2) e W) ≃* FreeGroup Unit :=
    (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hempty)).trans
      (PresentedGroup.emptyRelatorsEquiv Unit)
  have eKer : ↥hsrc.parityHom.ker ≃* FreeGroup Unit :=
    (indexTwoSchreierPresentationEquiv hsrc 0 e).symm.trans eFree
  exact ⟨hsrc, indexTwo_ker_parityHom_index hsrc, ⟨eFree⟩, ⟨eKer⟩⟩

/-- Concrete Tietze transformation witness: eliminating an auxiliary generator `Sum.inr ()` with
defining relator `b = a²` from a 2-generator presentation produces `IsFiniteTietzeEquiv` and an
explicit isomorphism onto `FreeGroup Unit`. -/
private theorem tietze_redundant_generator_witness :
    let w : FreeGroup Unit := FreeGroup.of () ^ 2
    let R : Set (FreeGroup Unit) := ∅
    let S : Set (FreeGroup (Unit ⊕ Unit)) :=
      Set.range (fun _ : Unit ↦ FreeGroup.of (Sum.inr ()) * (FreeGroup.map Sum.inl w)⁻¹) ∪
        FreeGroup.map Sum.inl '' R
    PresentedGroup.IsFiniteTietzeEquiv R S ∧
      Nontrivial (PresentedGroup S) ∧
      Nonempty (PresentedGroup S ≃* FreeGroup Unit) := by
  intro w R S
  have ht : PresentedGroup.IsFiniteTietzeEquiv R S :=
    tietzeAddGenerator_isFiniteTietzeEquiv R w
  have e : PresentedGroup S ≃* FreeGroup Unit :=
    (tietzeAddGeneratorEquiv R w).symm.trans (PresentedGroup.emptyRelatorsEquiv Unit)
  exact ⟨ht, e.toEquiv.nontrivial, ⟨e⟩⟩

/-- Concrete sharpness witness for presentation deficiency:
1. `FreeGroup (Fin 2)` has deficiency `2` and rational abelianization rank `2` (equality).
2. The nontrivial Klein four presentation `⟨x, y | x², y², [x, y]⟩` has deficiency `-1` and
   rational abelianization rank `0` (strict inequality `-1 < 0`). -/
private theorem deficiency_sharpness_witness :
    ((Nat.card (Fin 2) : ℤ) - ((∅ : Set (FreeGroup (Fin 2))).ncard : ℤ) = 2 ∧
      Module.finrank ℚ
        (ℚ ⊗[ℤ] Additive
          (Group.Abelianization (PresentedGroup (∅ : Set (FreeGroup (Fin 2)))))) = 2) ∧
    (let r₁ : FreeGroup (Fin 2) := FreeGroup.of (0 : Fin 2) ^ 2
     let r₂ : FreeGroup (Fin 2) := FreeGroup.of (1 : Fin 2) ^ 2
     let r₃ : FreeGroup (Fin 2) :=
       FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
         (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2))⁻¹
     let R : Set (FreeGroup (Fin 2)) := {r₁, r₂, r₃}
     R.Finite ∧
       Nontrivial (PresentedGroup R) ∧
       (Nat.card (Fin 2) : ℤ) - (R.ncard : ℤ) = -1 ∧
       Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) = 0) := by
  refine ⟨?_, ?_⟩
  · have h := deficiency_eq_abelianizationRank_of_empty (α := Fin 2)
    simpa [Nat.card_fin] using h
  · intro r₁ r₂ r₃ R
    have hfin : R.Finite := (Set.finite_singleton r₃).insert r₂ |>.insert r₁
    have h12 : r₁ ≠ r₂ := fun h ↦ by
      have h0 := congrArg (fun w ↦ Multiplicative.toAdd (freeGroupExponentSum w) 0) h
      simp [r₁, r₂, freeGroupExponentSum_of] at h0
    have h13 : r₁ ≠ r₃ := fun h ↦ by
      have h0 := congrArg (fun w ↦ Multiplicative.toAdd (freeGroupExponentSum w) 0) h
      simp [r₁, r₃, freeGroupExponentSum_of] at h0
    have h23 : r₂ ≠ r₃ := fun h ↦ by
      have h1 := congrArg (fun w ↦ Multiplicative.toAdd (freeGroupExponentSum w) 1) h
      simp [r₂, r₃, freeGroupExponentSum_of] at h1
    have hncard : R.ncard = 3 := by
      have h23fin : ({r₂, r₃} : Set (FreeGroup (Fin 2))).Finite :=
        (Set.finite_singleton r₃).insert r₂
      have hnot1 : r₁ ∉ ({r₂, r₃} : Set (FreeGroup (Fin 2))) := by simp [h12, h13]
      have hnot2 : r₂ ∉ ({r₃} : Set (FreeGroup (Fin 2))) := by simp [h23]
      change (insert r₁ (insert r₂ {r₃}) : Set (FreeGroup (Fin 2))).ncard = 3
      rw [Set.ncard_insert_of_notMem hnot1 h23fin,
        Set.ncard_insert_of_notMem hnot2 (Set.finite_singleton r₃), Set.ncard_singleton]
    have hdef : (Nat.card (Fin 2) : ℤ) - (R.ncard : ℤ) = -1 := by
      rw [Nat.card_fin, hncard]; norm_num
    have hnt : Nontrivial (PresentedGroup R) := by
      let f : Fin 2 → Multiplicative (ZMod 2) := fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else 1
      have hf : ∀ r ∈ R, FreeGroup.lift f r = 1 := by
        rintro r (rfl | rfl | rfl)
        · simp only [r₁, map_pow, FreeGroup.lift_apply_of, f, ↓reduceIte, ← ofAdd_nsmul]
          exact ofAdd_eq_one.mpr (by decide)
        · simp [r₂, f]
        · simp [r₃, f]
      have hne : PresentedGroup.toGroup hf (PresentedGroup.of (0 : Fin 2)) ≠ 1 := by
        rw [PresentedGroup.toGroup.of]; simp only [f, ↓reduceIte, ne_eq, ofAdd_eq_one]; decide
      exact ⟨⟨PresentedGroup.of 0, 1, fun h ↦ hne (by rw [h, map_one])⟩⟩
    have htwo : ∀ m : Additive (Group.Abelianization (PresentedGroup R)), (2 : ℤ) • m = 0 := by
      intro m
      obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of m
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
      let sqHom : FreeGroup (Fin 2) →* Group.Abelianization (PresentedGroup R) :=
        { toFun := fun u ↦ (Group.Abelianization.of (PresentedGroup.mk R u)) ^ 2
          map_one' := by simp
          map_mul' := fun u v ↦ by rw [map_mul, map_mul, mul_pow] }
      have hsq : sqHom = 1 := FreeGroup.ext_hom _ _ fun i ↦ by
        change (Group.Abelianization.of (PresentedGroup.of i : PresentedGroup R)) ^ 2 = 1
        rw [← map_pow, PresentedGroup.of, ← map_pow]
        fin_cases i
        · dsimp only
          rw [PresentedGroup.one_of_mem (Or.inl rfl : FreeGroup.of (0 : Fin 2) ^ 2 ∈ R), map_one]
        · dsimp only
          rw [PresentedGroup.one_of_mem
            (Or.inr (Or.inl rfl) : FreeGroup.of (1 : Fin 2) ^ 2 ∈ R), map_one]
      have hw : (Group.Abelianization.of (PresentedGroup.mk R w)) ^ 2 = 1 :=
        DFunLike.congr_fun hsq w
      change Additive.ofMul ((Group.Abelianization.of (PresentedGroup.mk R w)) ^ (2 : ℤ)) = 0
      rw [zpow_two, ← sq, hw, ofMul_one]
    have hsub : Subsingleton (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) :=
      subsingleton_rat_tensor_of_two_smul_eq_zero htwo
    exact ⟨hfin, hnt, hdef, Module.finrank_zero_of_subsingleton⟩

end NonVacuityWitnesses

end PaperLib.GroupTheory.SchreierProPInterop
