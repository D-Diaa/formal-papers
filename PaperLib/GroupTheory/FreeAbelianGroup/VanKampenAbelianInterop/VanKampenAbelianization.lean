/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Presentation.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Complex.Circle

import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.PathConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Van Kampen Presentations, Abelianization, and Free Abelian Relation Matrices

Bridges `TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Presentation.Basic` with
abelianization, pushouts in `CommGrpCat`, free abelian targets, trivial-intersection collapses,
and integer degree-one Mayer--Vietoris relation matrices under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicTopology.VanKampenCompactSuppInterop.abelianizedVanKampenRelations`,
  `abelianVanKampenQuotientEquiv`, `abelianVanKampenDesc`: abelianized van Kampen relations,
  quotient presentation, and descent into abelian groups.
* `PaperLib.AlgebraicTopology.VanKampenCompactSuppInterop.mayerVietorisRelator`,
  `mayerVietorisRelationMatrix`, `abelianFundamentalGroupEquivFreeAbelianQuotient`,
  `abelianFundamentalGroupHomEquivLeftKernel`: degree-one Mayer--Vietoris relation matrices and
  free abelian quotient presentations.

## Main results

* `PaperLib.AlgebraicTopology.VanKampenCompactSuppInterop.isPushout_abelianize_fundamentalGroup`
  and `vanKampenQuotientEquiv_abelianPushout`: pushout preservation under abelianization.
* `PaperLib.AlgebraicTopology.VanKampenCompactSuppInterop.vanKampenDesc_freeAbelianTarget_ext` and
  `eq_vanKampenDesc_freeAbelianTarget_iff`: extensionality for free abelian targets.
* `PaperLib.AlgebraicTopology.VanKampenCompactSuppInterop.vanKampenRelations_trivialInter_simp`,
  `abelianizedVanKampenRelations_trivialInter_simp`, and
  `vanKampenWideRelations_trivialInter_simp`: trivial-intersection collapses.
* `PaperLib.AlgebraicTopology.VanKampenCompactSuppInterop.mayerVietoris_vanishes_iff_vecMul`:
  left-kernel characterization of vanishing on Mayer--Vietoris relators.

## References

* [A. Hatcher, *Algebraic Topology*][hatcher02] (2002), Cambridge University Press, Cambridge,
  ISBN 0-521-79540-0.
* J. R. Munkres, *Elements of Algebraic Topology* (2018), CRC Press, Boca Raton, FL,
  doi:10.1201/9780429493911, ISBN 978-0-201-62728-2.
* J. J. Rotman, *An Introduction to Algebraic Topology* (1988), GTM 119, Springer-Verlag, New
  York, doi:10.1007/978-1-4612-4576-6, ISBN 978-0-387-96678-6.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology
open scoped FundamentalGroupoid Monoid.Coprod

namespace PaperLib.AlgebraicTopology.VanKampenCompactSuppInterop

private abbrev inclL {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X} (hxA : x ∈ A)
    (hxB : x ∈ B) :
    FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩ →* FundamentalGroup A ⟨x, hxA⟩ :=
  FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) ⟨x, Set.mem_inter hxA hxB⟩

private abbrev inclR {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X} (hxA : x ∈ A)
    (hxB : x ∈ B) :
    FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩ →* FundamentalGroup B ⟨x, hxB⟩ :=
  FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) ⟨x, Set.mem_inter hxA hxB⟩

private abbrev inclA {X : Type*} [TopologicalSpace X] {A : Set X} {x : X} (hxA : x ∈ A) :
    FundamentalGroup A ⟨x, hxA⟩ →* FundamentalGroup X x :=
  FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩

private abbrev inclB {X : Type*} [TopologicalSpace X] {B : Set X} {x : X} (hxB : x ∈ B) :
    FundamentalGroup B ⟨x, hxB⟩ →* FundamentalGroup X x :=
  FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩

private theorem monoidHom_prod_ext {G H K : Type*} [Group G] [Group H] [Group K]
    {f₁ f₂ : G × H →* K} (h₁ : ∀ u, f₁ (u, 1) = f₂ (u, 1)) (h₂ : ∀ v, f₁ (1, v) = f₂ (1, v)) :
    f₁ = f₂ :=
  MonoidHom.ext fun ⟨u, v⟩ ↦ by
    rw [show (u, v) = (u, 1) * (1, v) by simp, map_mul, map_mul, h₁ u, h₂ v]

private def coprodAbelianizationEquiv (G H : Type*) [Group G] [Group H] :
    Group.Abelianization (G ∗ H) ≃* Group.Abelianization G × Group.Abelianization H :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (Monoid.Coprod.lift
      ((MonoidHom.inl (Group.Abelianization G) (Group.Abelianization H)).comp
        Group.Abelianization.of)
      ((MonoidHom.inr (Group.Abelianization G) (Group.Abelianization H)).comp
        Group.Abelianization.of)))
    ((Group.Abelianization.map (Monoid.Coprod.inl : G →* G ∗ H)).coprod
      (Group.Abelianization.map (Monoid.Coprod.inr : H →* G ∗ H)))
    (Group.Abelianization.hom_ext _ _
      (Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp) (MonoidHom.ext fun _ ↦ by simp)))
    (MonoidHom.ext fun ⟨u, v⟩ ↦ by
      obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of G u
      obtain ⟨h, rfl⟩ := Group.Abelianization.surjective_of H v; simp)

/-! ### 1. Abelianization of free products and van Kampen pushouts -/

section AbelianizedRelations

variable {X : Type*} [TopologicalSpace X]

/-- Image of `TauCeti.vanKampenRelations A B x hxA hxB` in `π₁(A, x)ᵃᵇ × π₁(B, x)ᵃᵇ`. -/
def abelianizedVanKampenRelations (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) :
    Subgroup (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) ×
      Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) :=
  (TauCeti.vanKampenRelations A B x hxA hxB).map
    ((coprodAbelianizationEquiv _ _).toMonoidHom.comp Group.Abelianization.of)

/-- `abelianizedVanKampenRelations` is the subgroup generated by `(of (i_A g), (of (i_B g))⁻¹)`. -/
theorem abelianizedVanKampenRelations_eq_closure (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) :
    abelianizedVanKampenRelations A B x hxA hxB =
      Subgroup.closure (Set.range fun g : FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩ ↦
        (Group.Abelianization.of (G := FundamentalGroup A ⟨x, hxA⟩)
            (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
              ⟨x, Set.mem_inter hxA hxB⟩ g),
          (Group.Abelianization.of (G := FundamentalGroup B ⟨x, hxB⟩)
            (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
              ⟨x, Set.mem_inter hxA hxB⟩ g))⁻¹)) := by
  let f := (coprodAbelianizationEquiv (FundamentalGroup A ⟨x, hxA⟩)
    (FundamentalGroup B ⟨x, hxB⟩)).toMonoidHom.comp Group.Abelianization.of
  have hf_gen : ∀ g, f (Monoid.Coprod.inl (N := FundamentalGroup B ⟨x, hxB⟩) (inclL hxA hxB g) *
      (Monoid.Coprod.inr (M := FundamentalGroup A ⟨x, hxA⟩) (inclR hxA hxB g))⁻¹) =
      (Group.Abelianization.of (inclL hxA hxB g), (Group.Abelianization.of (inclR hxA hxB g))⁻¹) :=
    fun g ↦ by simp [f, coprodAbelianizationEquiv]
  refine le_antisymm ?_ ?_
  · rw [abelianizedVanKampenRelations, Subgroup.map_le_iff_le_comap,
      TauCeti.vanKampenRelations_def]
    refine Subgroup.normalClosure_le_normal ?_; rintro _ ⟨g, rfl⟩
    refine Subgroup.mem_comap.mpr ?_
    change f (Monoid.Coprod.inl (N := FundamentalGroup B ⟨x, hxB⟩) (inclL hxA hxB g) *
      (Monoid.Coprod.inr (M := FundamentalGroup A ⟨x, hxA⟩) (inclR hxA hxB g))⁻¹) ∈ _
    rw [hf_gen g]; exact Subgroup.subset_closure ⟨g, rfl⟩
  · rw [Subgroup.closure_le]; rintro _ ⟨g, rfl⟩
    change (Group.Abelianization.of (inclL hxA hxB g),
      (Group.Abelianization.of (inclR hxA hxB g))⁻¹) ∈ abelianizedVanKampenRelations A B x hxA hxB
    rw [← hf_gen g]
    exact Subgroup.mem_map_of_mem f (TauCeti.mul_inv_mem_vanKampenRelations A B x hxA hxB g)

/-- Each intersection loop yields a relator in `abelianizedVanKampenRelations`. -/
theorem mem_abelianizedVanKampenRelations (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B)
    (g : FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩) :
    (Group.Abelianization.of (G := FundamentalGroup A ⟨x, hxA⟩)
        (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
          ⟨x, Set.mem_inter hxA hxB⟩ g),
      (Group.Abelianization.of (G := FundamentalGroup B ⟨x, hxB⟩)
        (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
          ⟨x, Set.mem_inter hxA hxB⟩ g))⁻¹) ∈
      abelianizedVanKampenRelations A B x hxA hxB := by
  rw [abelianizedVanKampenRelations_eq_closure]; exact Subgroup.subset_closure ⟨g, rfl⟩

/-- Kernel containment criterion for `abelianizedVanKampenRelations`. -/
theorem abelianizedVanKampenRelations_le_ker_iff {K : Type*} [Group K]
    (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B)
    (f : Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) ×
      Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩) →* K) :
    abelianizedVanKampenRelations A B x hxA hxB ≤ f.ker ↔
      ∀ g : FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩,
        f (Group.Abelianization.of (G := FundamentalGroup A ⟨x, hxA⟩)
            (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
              ⟨x, Set.mem_inter hxA hxB⟩ g), 1) =
          f (1, Group.Abelianization.of (G := FundamentalGroup B ⟨x, hxB⟩)
            (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
              ⟨x, Set.mem_inter hxA hxB⟩ g)) := by
  have hsplit : ∀ g, (Group.Abelianization.of (inclL hxA hxB g),
      (Group.Abelianization.of (inclR hxA hxB g))⁻¹) =
      (Group.Abelianization.of (inclL hxA hxB g), 1) *
        (1, Group.Abelianization.of (inclR hxA hxB g))⁻¹ := fun _ ↦ by simp
  rw [abelianizedVanKampenRelations_eq_closure]
  refine ⟨fun h g ↦ ?_, fun h ↦ (Subgroup.closure_le _).2 fun _ ⟨g, hg⟩ ↦ ?_⟩
  · have hmem := MonoidHom.mem_ker.mp (h (Subgroup.subset_closure ⟨g, rfl⟩))
    change f (Group.Abelianization.of (inclL hxA hxB g),
      (Group.Abelianization.of (inclR hxA hxB g))⁻¹) = 1 at hmem
    rwa [hsplit g, map_mul, map_inv, mul_inv_eq_one] at hmem
  · rw [← hg]; refine MonoidHom.mem_ker.mpr ?_
    change f (Group.Abelianization.of (inclL hxA hxB g),
      (Group.Abelianization.of (inclR hxA hxB g))⁻¹) = 1
    rw [hsplit g, map_mul, map_inv, mul_inv_eq_one]; exact h g

/-- Coproduct homomorphism criterion for `abelianizedVanKampenRelations`. -/
theorem abelianizedVanKampenRelations_le_ker_coprod_iff {K : Type*} [CommGroup K]
    (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B)
    (fA : Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) →* K)
    (fB : Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩) →* K) :
    abelianizedVanKampenRelations A B x hxA hxB ≤ (fA.coprod fB).ker ↔
      fA.comp (Group.Abelianization.map (H := FundamentalGroup A ⟨x, hxA⟩)
          (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
            ⟨x, Set.mem_inter hxA hxB⟩)) =
        fB.comp (Group.Abelianization.map (H := FundamentalGroup B ⟨x, hxB⟩)
          (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
            ⟨x, Set.mem_inter hxA hxB⟩)) := by
  rw [abelianizedVanKampenRelations_le_ker_iff]; refine ⟨fun h ↦ ?_, fun h g ↦ ?_⟩
  · apply Group.Abelianization.hom_ext; apply MonoidHom.ext; intro g
    change fA (Group.Abelianization.map (inclL hxA hxB) (Group.Abelianization.of g)) =
      fB (Group.Abelianization.map (inclR hxA hxB) (Group.Abelianization.of g))
    rw [Group.Abelianization.map_of, Group.Abelianization.map_of]
    have hg := h g
    change (fA.coprod fB) (Group.Abelianization.of (inclL hxA hxB g), 1) =
      (fA.coprod fB) (1, Group.Abelianization.of (inclR hxA hxB g)) at hg
    simpa only [MonoidHom.coprod_apply, map_one, mul_one, one_mul] using hg
  · have hg := DFunLike.congr_fun h (Group.Abelianization.of g)
    change fA (Group.Abelianization.map (inclL hxA hxB) (Group.Abelianization.of g)) =
      fB (Group.Abelianization.map (inclR hxA hxB) (Group.Abelianization.of g)) at hg
    rw [Group.Abelianization.map_of, Group.Abelianization.map_of] at hg
    change (fA.coprod fB) (Group.Abelianization.of (inclL hxA hxB g), 1) =
      (fA.coprod fB) (1, Group.Abelianization.of (inclR hxA hxB g))
    simpa only [MonoidHom.coprod_apply, map_one, mul_one, one_mul] using hg

end AbelianizedRelations

section AbelianPushout

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}
  (hCover : interior A ∪ interior B = Set.univ) (hA : IsPathConnected A)
  (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)

include hCover hA hB hAB in
/-- **Abelianized Seifert--van Kampen pushout in `CommGrpCat`.** -/
theorem isPushout_abelianize_fundamentalGroup :
    IsPushout
      (GrpCat.abelianize.map (GrpCat.ofHom (FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_left) (⟨x, Set.mem_inter hxA hxB⟩ : ↥(A ∩ B)))))
      (GrpCat.abelianize.map (GrpCat.ofHom (FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_right) (⟨x, Set.mem_inter hxA hxB⟩ : ↥(A ∩ B)))))
      (GrpCat.abelianize.map (GrpCat.ofHom
        (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩)))
      (GrpCat.abelianize.map (GrpCat.ofHom
        (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩))) :=
  let : GrpCat.abelianize.IsLeftAdjoint := ⟨_, ⟨GrpCat.abelianizeAdj⟩⟩
  (TauCeti.isPushout_fundamentalGroup hCover hA hB hAB hxA hxB).map GrpCat.abelianize

/-- Explicit quotient presentation isomorphism
`(π₁(A, x)ᵃᵇ × π₁(B, x)ᵃᵇ) ⧸ abelianizedVanKampenRelations A B x hxA hxB ≃* π₁(X, x)ᵃᵇ`. -/
def abelianVanKampenQuotientEquiv :
    (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) ×
      Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ⧸
        abelianizedVanKampenRelations A B x hxA hxB ≃*
      Group.Abelianization (FundamentalGroup X x) :=
  (QuotientGroup.congr (abelianizedVanKampenRelations A B x hxA hxB)
    ((TauCeti.vanKampenRelations A B x hxA hxB).map Group.Abelianization.of)
    (coprodAbelianizationEquiv (FundamentalGroup A ⟨x, hxA⟩)
      (FundamentalGroup B ⟨x, hxB⟩)).symm
    (by rw [abelianizedVanKampenRelations, Subgroup.map_map]; congr 1
        apply MonoidHom.ext; intro g; simp)).trans
    ((Group.Abelianization.quotientMulEquiv
      (TauCeti.vanKampenRelations A B x hxA hxB)).symm.trans
      (TauCeti.vanKampenQuotientEquiv hxA hxB hCover hA hB hAB).abelianizationCongr)

/-- Evaluation of `abelianVanKampenQuotientEquiv` on a quotient coset. -/
@[simp] theorem abelianVanKampenQuotientEquiv_mk
    (p : Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) ×
      Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) :
    abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB (QuotientGroup.mk p) =
      Group.Abelianization.map (H := FundamentalGroup X x)
          (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩) p.1 *
        Group.Abelianization.map (H := FundamentalGroup X x)
          (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩) p.2 := by
  obtain ⟨u, v⟩ := p
  refine QuotientGroup.induction_on u fun a ↦ QuotientGroup.induction_on v fun b ↦ ?_
  change abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB
      (QuotientGroup.mk (Group.Abelianization.of a, Group.Abelianization.of b)) =
    Group.Abelianization.of (inclA hxA a) * Group.Abelianization.of (inclB hxB b)
  rw [abelianVanKampenQuotientEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    QuotientGroup.congr_mk]
  have hsymm : (coprodAbelianizationEquiv (FundamentalGroup A ⟨x, hxA⟩)
      (FundamentalGroup B ⟨x, hxB⟩)).symm (Group.Abelianization.of a, Group.Abelianization.of b) =
      Group.Abelianization.of (Monoid.Coprod.inl a * Monoid.Coprod.inr b) := by
    simp [coprodAbelianizationEquiv]
  rw [hsymm, Group.Abelianization.quotientMulEquiv_symm_mk, Group.Abelianization.map_of,
    Group.abelianizationCongr_of, QuotientGroup.mk'_apply, TauCeti.vanKampenQuotientEquiv_mk,
    map_mul, TauCeti.vanKampenLift_apply_inl, TauCeti.vanKampenLift_apply_inr]
  change Group.Abelianization.of (inclA hxA a * inclB hxB b) = _; rw [map_mul]

/-- Inverse evaluation of `abelianVanKampenQuotientEquiv` on the image of `π₁(A, x)ᵃᵇ`. -/
@[simp] theorem abelianVanKampenQuotientEquiv_symm_map_left
    (u : Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩)) :
    (abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB).symm
        (Group.Abelianization.map (H := FundamentalGroup X x)
          (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩) u) =
      QuotientGroup.mk (u, 1) :=
  (MulEquiv.symm_apply_eq _).mpr (by simp)

/-- Inverse evaluation of `abelianVanKampenQuotientEquiv` on the image of `π₁(B, x)ᵃᵇ`. -/
@[simp] theorem abelianVanKampenQuotientEquiv_symm_map_right
    (v : Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) :
    (abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB).symm
        (Group.Abelianization.map (H := FundamentalGroup X x)
          (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩) v) =
      QuotientGroup.mk (1, v) :=
  (MulEquiv.symm_apply_eq _).mpr (by simp)

include hCover hA hB hAB in
private theorem isPushout_ab_map :
    IsPushout
      (CommGrpCat.ofHom (Group.Abelianization.map (H := FundamentalGroup A ⟨x, hxA⟩)
        (inclL hxA hxB)))
      (CommGrpCat.ofHom (Group.Abelianization.map (H := FundamentalGroup B ⟨x, hxB⟩)
        (inclR hxA hxB)))
      (CommGrpCat.ofHom (Group.Abelianization.map (H := FundamentalGroup X x) (inclA hxA)))
      (CommGrpCat.ofHom (Group.Abelianization.map (H := FundamentalGroup X x) (inclB hxB))) :=
  isPushout_abelianize_fundamentalGroup hCover hA hB hAB hxA hxB

include hCover hA hB hAB in
/-- The explicit quotient modulo `abelianizedVanKampenRelations` is a pushout in `CommGrpCat`. -/
theorem isPushout_abelianVanKampenQuotient :
    IsPushout
      (CommGrpCat.ofHom (Group.Abelianization.map (H := FundamentalGroup A ⟨x, hxA⟩)
        (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
          (⟨x, Set.mem_inter hxA hxB⟩ : ↥(A ∩ B)))))
      (CommGrpCat.ofHom (Group.Abelianization.map (H := FundamentalGroup B ⟨x, hxB⟩)
        (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
          (⟨x, Set.mem_inter hxA hxB⟩ : ↥(A ∩ B)))))
      (CommGrpCat.ofHom ((QuotientGroup.mk'
        (abelianizedVanKampenRelations A B x hxA hxB)).comp (MonoidHom.inl _ _)))
      (CommGrpCat.ofHom ((QuotientGroup.mk'
        (abelianizedVanKampenRelations A B x hxA hxB)).comp (MonoidHom.inr _ _))) := by
  refine (isPushout_ab_map hCover hA hB hAB hxA hxB).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB).symm.toCommGrpIso
    (by simp) (by simp) ?_ ?_
  · apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro u
    exact abelianVanKampenQuotientEquiv_symm_map_left hCover hA hB hAB hxA hxB u
  · apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro v
    exact abelianVanKampenQuotientEquiv_symm_map_right hCover hA hB hAB hxA hxB v

/-- **Centerpiece van Kampen--abelianization pushout bridge.** -/
theorem vanKampenQuotientEquiv_abelianPushout :
    IsPushout
        (GrpCat.abelianize.map (GrpCat.ofHom (FundamentalGroup.map
          (ContinuousMap.inclusion inter_subset_left) (⟨x, Set.mem_inter hxA hxB⟩ : ↥(A ∩ B)))))
        (GrpCat.abelianize.map (GrpCat.ofHom (FundamentalGroup.map
          (ContinuousMap.inclusion inter_subset_right) (⟨x, Set.mem_inter hxA hxB⟩ : ↥(A ∩ B)))))
        (GrpCat.abelianize.map (GrpCat.ofHom
          (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩)))
        (GrpCat.abelianize.map (GrpCat.ofHom
          (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩))) ∧
      IsPushout
        (CommGrpCat.ofHom (Group.Abelianization.map (H := FundamentalGroup A ⟨x, hxA⟩)
          (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
            (⟨x, Set.mem_inter hxA hxB⟩ : ↥(A ∩ B)))))
        (CommGrpCat.ofHom (Group.Abelianization.map (H := FundamentalGroup B ⟨x, hxB⟩)
          (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
            (⟨x, Set.mem_inter hxA hxB⟩ : ↥(A ∩ B)))))
        (CommGrpCat.ofHom ((QuotientGroup.mk'
          (abelianizedVanKampenRelations A B x hxA hxB)).comp (MonoidHom.inl _ _)))
        (CommGrpCat.ofHom ((QuotientGroup.mk'
          (abelianizedVanKampenRelations A B x hxA hxB)).comp (MonoidHom.inr _ _))) ∧
      (∀ u : Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩),
        abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB (QuotientGroup.mk (u, 1)) =
          Group.Abelianization.map (H := FundamentalGroup X x)
            (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩) u) ∧
      (∀ v : Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩),
        abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB (QuotientGroup.mk (1, v)) =
          Group.Abelianization.map (H := FundamentalGroup X x)
            (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩) v) :=
  ⟨isPushout_abelianize_fundamentalGroup hCover hA hB hAB hxA hxB,
    isPushout_abelianVanKampenQuotient hCover hA hB hAB hxA hxB,
    fun _ ↦ by simp, fun _ ↦ by simp⟩

end AbelianPushout

/-! ### 2. Free abelian targets and coordinatewise extensionality -/

section FreeAbelianTargets

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}

/-- Coordinatewise compatibility criterion into `Multiplicative (FreeAbelianGroup α)`. -/
theorem freeAbelianTarget_compat_iff {α : Type*} (hxA : x ∈ A) (hxB : x ∈ B)
    (fA : FundamentalGroup A ⟨x, hxA⟩ →* Multiplicative (FreeAbelianGroup α))
    (fB : FundamentalGroup B ⟨x, hxB⟩ →* Multiplicative (FreeAbelianGroup α)) :
    fA.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        ⟨x, Set.mem_inter hxA hxB⟩) =
      fB.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        ⟨x, Set.mem_inter hxA hxB⟩) ↔
      ∀ (a : α) (g : FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩),
        FreeAbelianGroup.coeff a (fA (FundamentalGroup.map
            (ContinuousMap.inclusion inter_subset_left) ⟨x, Set.mem_inter hxA hxB⟩ g)).toAdd =
          FreeAbelianGroup.coeff a (fB (FundamentalGroup.map
            (ContinuousMap.inclusion inter_subset_right) ⟨x, Set.mem_inter hxA hxB⟩ g)).toAdd :=
  ⟨fun h a g ↦ congrArg (fun z ↦ FreeAbelianGroup.coeff a z.toAdd) (DFunLike.congr_fun h g),
    fun h ↦ by
      ext g; apply Multiplicative.toAdd.injective
      apply (FreeAbelianGroup.equivFinsupp α).injective; ext a; exact h a g⟩

/-- Induced homomorphism out of `π₁(X, x)ᵃᵇ` into `Multiplicative M`. -/
@[expose] def abelianVanKampenDesc {M : Type*} [AddCommGroup M]
    (hCover : interior A ∪ interior B = Set.univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (fA : FundamentalGroup A ⟨x, hxA⟩ →* Multiplicative M)
    (fB : FundamentalGroup B ⟨x, hxB⟩ →* Multiplicative M)
    (hcompat : fA.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        ⟨x, Set.mem_inter hxA hxB⟩) =
      fB.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        ⟨x, Set.mem_inter hxA hxB⟩)) :
    Group.Abelianization (FundamentalGroup X x) →* Multiplicative M :=
  Group.Abelianization.lift (TauCeti.vanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat)

section DescProps

variable {M : Type*} [AddCommGroup M]
  (hCover : interior A ∪ interior B = Set.univ) (hA : IsPathConnected A)
  (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
  (fA : FundamentalGroup A ⟨x, hxA⟩ →* Multiplicative M)
  (fB : FundamentalGroup B ⟨x, hxB⟩ →* Multiplicative M)
  (hcompat : fA.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
      ⟨x, Set.mem_inter hxA hxB⟩) =
    fB.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
      ⟨x, Set.mem_inter hxA hxB⟩))

/-- Precomposing `abelianVanKampenDesc` with `Group.Abelianization.of` recovers `vanKampenDesc`. -/
@[simp] theorem abelianVanKampenDesc_comp_of :
    (abelianVanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat).comp
        Group.Abelianization.of =
      TauCeti.vanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat := rfl

/-- `abelianVanKampenDesc` restricts on `π₁(A, x)ᵃᵇ` to `Group.Abelianization.lift fA`. -/
@[simp] theorem abelianVanKampenDesc_comp_map_left :
    (abelianVanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat).comp
        (Group.Abelianization.map (H := FundamentalGroup X x)
          (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩)) =
      Group.Abelianization.lift fA := by
  apply Group.Abelianization.hom_ext; apply MonoidHom.ext; intro g
  change abelianVanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat
      (Group.Abelianization.map (H := FundamentalGroup X x) (inclA hxA)
        (Group.Abelianization.of g)) = Group.Abelianization.lift fA (Group.Abelianization.of g)
  rw [Group.Abelianization.map_of, abelianVanKampenDesc, Group.Abelianization.lift_apply_of,
    Group.Abelianization.lift_apply_of]
  exact TauCeti.vanKampenDesc_map_left hCover hA hB hAB hxA hxB fA fB hcompat g

/-- `abelianVanKampenDesc` restricts on `π₁(B, x)ᵃᵇ` to `Group.Abelianization.lift fB`. -/
@[simp] theorem abelianVanKampenDesc_comp_map_right :
    (abelianVanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat).comp
        (Group.Abelianization.map (H := FundamentalGroup X x)
          (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩)) =
      Group.Abelianization.lift fB := by
  apply Group.Abelianization.hom_ext; apply MonoidHom.ext; intro g
  change abelianVanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat
      (Group.Abelianization.map (H := FundamentalGroup X x) (inclB hxB)
        (Group.Abelianization.of g)) = Group.Abelianization.lift fB (Group.Abelianization.of g)
  rw [Group.Abelianization.map_of, abelianVanKampenDesc, Group.Abelianization.lift_apply_of,
    Group.Abelianization.lift_apply_of]
  exact TauCeti.vanKampenDesc_map_right hCover hA hB hAB hxA hxB fA fB hcompat g

/-- Factorization of `abelianVanKampenDesc` across `abelianVanKampenQuotientEquiv`. -/
theorem abelianVanKampenDesc_comp_abelianVanKampenQuotientEquiv :
    (abelianVanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat).comp
        (abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB).toMonoidHom =
      QuotientGroup.lift (abelianizedVanKampenRelations A B x hxA hxB)
        ((Group.Abelianization.lift fA).coprod (Group.Abelianization.lift fB))
        ((abelianizedVanKampenRelations_le_ker_coprod_iff A B x hxA hxB _ _).mpr (by
          apply Group.Abelianization.hom_ext; apply MonoidHom.ext; intro g
          change Group.Abelianization.lift fA
              (Group.Abelianization.map (H := FundamentalGroup A ⟨x, hxA⟩) (inclL hxA hxB)
                (Group.Abelianization.of g)) =
            Group.Abelianization.lift fB
              (Group.Abelianization.map (H := FundamentalGroup B ⟨x, hxB⟩) (inclR hxA hxB)
                (Group.Abelianization.of g))
          rw [Group.Abelianization.map_of, Group.Abelianization.map_of,
            Group.Abelianization.lift_apply_of, Group.Abelianization.lift_apply_of]
          exact DFunLike.congr_fun hcompat g)) := by
  apply QuotientGroup.monoidHom_ext; apply monoidHom_prod_ext
  · intro u
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply,
      QuotientGroup.lift_mk, MonoidHom.coprod_apply, map_one, mul_one,
      abelianVanKampenQuotientEquiv_mk]
    exact DFunLike.congr_fun
      (abelianVanKampenDesc_comp_map_left hCover hA hB hAB hxA hxB fA fB hcompat) u
  · intro v
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply,
      QuotientGroup.lift_mk, MonoidHom.coprod_apply, map_one, one_mul,
      abelianVanKampenQuotientEquiv_mk]
    exact DFunLike.congr_fun
      (abelianVanKampenDesc_comp_map_right hCover hA hB hAB hxA hxB fA fB hcompat) v

end DescProps

/-- **Coordinatewise extensionality for van Kampen homomorphisms into free abelian groups.** -/
theorem vanKampenDesc_freeAbelianTarget_ext {α : Type*}
    (hCover : interior A ∪ interior B = Set.univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (φ ψ : FundamentalGroup X x →* Multiplicative (FreeAbelianGroup α)) :
    φ = ψ ↔
      (∀ (a : α) (g : FundamentalGroup A ⟨x, hxA⟩),
        FreeAbelianGroup.coeff a
            (φ (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩ g)).toAdd =
          FreeAbelianGroup.coeff a
            (ψ (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩ g)).toAdd) ∧
      (∀ (a : α) (h : FundamentalGroup B ⟨x, hxB⟩),
        FreeAbelianGroup.coeff a
            (φ (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩ h)).toAdd =
          FreeAbelianGroup.coeff a
            (ψ (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩ h)).toAdd) := by
  refine ⟨by rintro rfl; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  refine TauCeti.vanKampen_hom_ext hCover hA hB hAB hxA hxB ?_ ?_ <;>
    (ext g; apply Multiplicative.toAdd.injective; apply (FreeAbelianGroup.equivFinsupp α).injective
     ext a)
  · exact hL a g
  · exact hR a g

section FreeAbelianCoeffProps

variable {α : Type*}
  (hCover : interior A ∪ interior B = Set.univ) (hA : IsPathConnected A)
  (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
  (fA : FundamentalGroup A ⟨x, hxA⟩ →* Multiplicative (FreeAbelianGroup α))
  (fB : FundamentalGroup B ⟨x, hxB⟩ →* Multiplicative (FreeAbelianGroup α))
  (hcompat : fA.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
      ⟨x, Set.mem_inter hxA hxB⟩) =
    fB.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
      ⟨x, Set.mem_inter hxA hxB⟩))

/-- Coordinatewise characterization of equality with `TauCeti.vanKampenDesc`. -/
theorem eq_vanKampenDesc_freeAbelianTarget_iff
    (φ : FundamentalGroup X x →* Multiplicative (FreeAbelianGroup α)) :
    φ = TauCeti.vanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat ↔
      (∀ (a : α) (g : FundamentalGroup A ⟨x, hxA⟩),
        FreeAbelianGroup.coeff a
            (φ (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩ g)).toAdd =
          FreeAbelianGroup.coeff a (fA g).toAdd) ∧
      (∀ (a : α) (h : FundamentalGroup B ⟨x, hxB⟩),
        FreeAbelianGroup.coeff a
            (φ (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩ h)).toAdd =
          FreeAbelianGroup.coeff a (fB h).toAdd) := by
  rw [vanKampenDesc_freeAbelianTarget_ext hCover hA hB hAB hxA hxB φ]
  simp [TauCeti.vanKampenDesc_map_left, TauCeti.vanKampenDesc_map_right]

/-- Coordinate evaluation of `TauCeti.vanKampenDesc` on `π₁(A, x)`. -/
@[scoped simp] theorem coeff_vanKampenDesc_freeAbelianTarget_left
    (a : α) (g : FundamentalGroup A ⟨x, hxA⟩) :
    FreeAbelianGroup.coeff a (TauCeti.vanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat
        (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩ g)).toAdd =
      FreeAbelianGroup.coeff a (fA g).toAdd := by rw [TauCeti.vanKampenDesc_map_left]

/-- Coordinate evaluation of `TauCeti.vanKampenDesc` on `π₁(B, x)`. -/
@[scoped simp] theorem coeff_vanKampenDesc_freeAbelianTarget_right
    (a : α) (h : FundamentalGroup B ⟨x, hxB⟩) :
    FreeAbelianGroup.coeff a (TauCeti.vanKampenDesc hCover hA hB hAB hxA hxB fA fB hcompat
        (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩ h)).toAdd =
      FreeAbelianGroup.coeff a (fB h).toAdd := by rw [TauCeti.vanKampenDesc_map_right]

end FreeAbelianCoeffProps

end FreeAbelianTargets

/-! ### 3. Trivial intersection simplification -/

section TrivialInter

variable {X : Type*} [TopologicalSpace X]

/-- When `π₁(A ∩ B, x)` is subsingleton, `TauCeti.vanKampenRelations` collapses to `⊥`. -/
@[scoped simp] theorem vanKampenRelations_trivialInter_simp
    (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B)
    [Subsingleton (FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩)] :
    TauCeti.vanKampenRelations A B x hxA hxB = ⊥ := by
  rw [eq_bot_iff, TauCeti.vanKampenRelations_def]
  apply Subgroup.normalClosure_le_normal; rintro _ ⟨g, rfl⟩; rw [Subsingleton.elim g 1]
  change Monoid.Coprod.inl (N := FundamentalGroup B ⟨x, hxB⟩) (inclL hxA hxB 1) *
      (Monoid.Coprod.inr (M := FundamentalGroup A ⟨x, hxA⟩) (inclR hxA hxB 1))⁻¹ ∈
    (⊥ : Subgroup _); simp

/-- Corollary of `vanKampenRelations_trivialInter_simp` when `A ∩ B` is simply connected. -/
theorem vanKampenRelations_eq_bot_of_isSimplyConnected
    (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) (hAB : IsSimplyConnected (A ∩ B)) :
    TauCeti.vanKampenRelations A B x hxA hxB = ⊥ :=
  let : SimplyConnectedSpace ↥(A ∩ B) := hAB.simplyConnectedSpace
  vanKampenRelations_trivialInter_simp A B x hxA hxB

/-- When `π₁(A ∩ B, x)` is subsingleton, `abelianizedVanKampenRelations` collapses to `⊥`. -/
@[simp] theorem abelianizedVanKampenRelations_trivialInter_simp
    (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B)
    [Subsingleton (FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩)] :
    abelianizedVanKampenRelations A B x hxA hxB = ⊥ := by
  rw [abelianizedVanKampenRelations, vanKampenRelations_trivialInter_simp, Subgroup.map_bot]

/-- Corollary of `abelianizedVanKampenRelations_trivialInter_simp` when `A ∩ B` is simply
connected. -/
theorem abelianizedVanKampenRelations_eq_bot_of_isSimplyConnected
    (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) (hAB : IsSimplyConnected (A ∩ B)) :
    abelianizedVanKampenRelations A B x hxA hxB = ⊥ :=
  let : SimplyConnectedSpace ↥(A ∩ B) := hAB.simplyConnectedSpace
  abelianizedVanKampenRelations_trivialInter_simp A B x hxA hxB

/-- When `π₁(C, x)` is subsingleton, `TauCeti.vanKampenWideRelations` collapses to `⊥`. -/
@[scoped simp] theorem vanKampenWideRelations_trivialInter_simp {ι : Type*} {U : ι → Set X}
    (C : Set X) (hCU : ∀ i, C ⊆ U i) {x : X} (hx : x ∈ C)
    [Subsingleton (FundamentalGroup C ⟨x, hx⟩)] :
    TauCeti.vanKampenWideRelations C hCU hx = ⊥ := by
  let iMap (k : ι) : FundamentalGroup C ⟨x, hx⟩ →* FundamentalGroup (U k) ⟨x, hCU k hx⟩ :=
    FundamentalGroup.map (ContinuousMap.inclusion (hCU k)) ⟨x, hx⟩
  rw [eq_bot_iff, TauCeti.vanKampenWideRelations_def]
  apply Subgroup.normalClosure_le_normal; rintro _ ⟨i, j, g, rfl⟩; rw [Subsingleton.elim g 1]
  change Monoid.CoprodI.of (M := fun k ↦ FundamentalGroup (U k) ⟨x, hCU k hx⟩) (iMap i 1) *
      (Monoid.CoprodI.of (M := fun k ↦ FundamentalGroup (U k) ⟨x, hCU k hx⟩) (iMap j 1))⁻¹ ∈
    (⊥ : Subgroup _); simp

/-- Corollary of `vanKampenWideRelations_trivialInter_simp` when `C` is simply connected. -/
theorem vanKampenWideRelations_eq_bot_of_isSimplyConnected {ι : Type*} {U : ι → Set X}
    (C : Set X) (hCU : ∀ i, C ⊆ U i) {x : X} (hx : x ∈ C) (hC : IsSimplyConnected C) :
    TauCeti.vanKampenWideRelations C hCU hx = ⊥ :=
  let : SimplyConnectedSpace C := hC.simplyConnectedSpace
  vanKampenWideRelations_trivialInter_simp C hCU hx

/-- When `A ∩ B` is simply connected, `TauCeti.vanKampenQuotientEquiv` agrees with
`TauCeti.vanKampenEquiv` on quotient classes. -/
theorem vanKampenQuotientEquiv_mk_eq_vanKampenEquiv {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = Set.univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsSimplyConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (g : FundamentalGroup A ⟨x, hxA⟩ ∗ FundamentalGroup B ⟨x, hxB⟩) :
    TauCeti.vanKampenQuotientEquiv hxA hxB hCover hA hB hAB.isPathConnected (QuotientGroup.mk g) =
      TauCeti.vanKampenEquiv hCover hA hB hAB hxA hxB g := by
  rw [TauCeti.vanKampenQuotientEquiv_mk]
  exact (DFunLike.congr_fun (TauCeti.vanKampenEquiv_toMonoidHom hCover hA hB hAB hxA hxB) g).symm

end TrivialInter

/-! ### 4. Mayer--Vietoris degree-one relation matrices and witness -/

section RelationMatrix

private theorem coeff_freeAbelian_map_of_inj {α β : Type*} (f : α → β)
    (hf : Function.Injective f) (u : FreeAbelianGroup α) (a : α) :
    FreeAbelianGroup.coeff (f a) (FreeAbelianGroup.map f u) = FreeAbelianGroup.coeff a u := by
  classical
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x => simp [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.coeff_of, hf.eq_iff]
  | neg _ ha => rw [map_neg, map_neg, ha, map_neg] | add _ _ ha hb => simp [ha, hb]

private theorem coeff_freeAbelian_map_of_ne {α β : Type*} (f : α → β)
    (u : FreeAbelianGroup α) (b : β) (hb : ∀ a, f a ≠ b) :
    FreeAbelianGroup.coeff b (FreeAbelianGroup.map f u) = 0 := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp | of x => simp [FreeAbelianGroup.coeff_of_of_ne (hb x).symm]
  | neg _ ha => rw [map_neg, map_neg, ha, neg_zero] | add _ _ ha hb' => simp [ha, hb']

/-- Canonical equivalence
`FreeAbelianGroup (ιA ⊕ ιB) ≃+ FreeAbelianGroup ιA × FreeAbelianGroup ιB`. -/
@[expose] def freeAbelianGroupSumEquiv (ιA ιB : Type*) :
    FreeAbelianGroup (ιA ⊕ ιB) ≃+ FreeAbelianGroup ιA × FreeAbelianGroup ιB :=
  let toFun := FreeAbelianGroup.lift (Sum.elim (fun i : ιA ↦ (FreeAbelianGroup.of i, 0))
    (fun j : ιB ↦ (0, FreeAbelianGroup.of j)))
  let invFun := (FreeAbelianGroup.map (Sum.inl : ιA → ιA ⊕ ιB)).coprod
    (FreeAbelianGroup.map Sum.inr)
  have hL : toFun.comp (FreeAbelianGroup.map Sum.inl) = AddMonoidHom.inl _ _ :=
    FreeAbelianGroup.lift_ext _ _ fun _ ↦ by simp [toFun]
  have hR : toFun.comp (FreeAbelianGroup.map Sum.inr) = AddMonoidHom.inr _ _ :=
    FreeAbelianGroup.lift_ext _ _ fun _ ↦ by simp [toFun]
  AddMonoidHom.toAddEquiv toFun invFun
    (FreeAbelianGroup.lift_ext _ _ fun r ↦ by cases r <;> simp [toFun, invFun])
    (AddMonoidHom.ext fun ⟨u, v⟩ ↦ by
      change toFun (FreeAbelianGroup.map Sum.inl u + FreeAbelianGroup.map Sum.inr v) = (u, v)
      rw [map_add, ← AddMonoidHom.comp_apply, hL, ← AddMonoidHom.comp_apply, hR]; simp)

/-- Evaluation of `freeAbelianGroupSumEquiv` on `FreeAbelianGroup.of (Sum.inl i)`. -/
@[simp] theorem freeAbelianGroupSumEquiv_of_inl {ιA ιB : Type*} (i : ιA) :
    freeAbelianGroupSumEquiv ιA ιB (FreeAbelianGroup.of (Sum.inl i)) =
      (FreeAbelianGroup.of i, 0) := rfl

/-- Evaluation of `freeAbelianGroupSumEquiv` on `FreeAbelianGroup.of (Sum.inr j)`. -/
@[simp] theorem freeAbelianGroupSumEquiv_of_inr {ιA ιB : Type*} (j : ιB) :
    freeAbelianGroupSumEquiv ιA ιB (FreeAbelianGroup.of (Sum.inr j)) =
      (0, FreeAbelianGroup.of j) := rfl

/-- Pointwise evaluation of `(freeAbelianGroupSumEquiv ιA ιB).symm`. -/
@[simp] theorem freeAbelianGroupSumEquiv_symm_apply {ιA ιB : Type*}
    (p : FreeAbelianGroup ιA × FreeAbelianGroup ιB) :
    (freeAbelianGroupSumEquiv ιA ιB).symm p =
      FreeAbelianGroup.map Sum.inl p.1 + FreeAbelianGroup.map Sum.inr p.2 := rfl

/-- The `k`-th degree-one Mayer--Vietoris relator `Sum.inl (α k) - Sum.inr (β k)`. -/
@[expose] def mayerVietorisRelator {ιA ιB ιAB : Type*}
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) (k : ιAB) :
    FreeAbelianGroup (ιA ⊕ ιB) :=
  FreeAbelianGroup.map Sum.inl (α k) - FreeAbelianGroup.map Sum.inr (β k)

/-- Definitional formula for `mayerVietorisRelator`. -/
theorem mayerVietorisRelator_def {ιA ιB ιAB : Type*}
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) (k : ιAB) :
    mayerVietorisRelator α β k =
      FreeAbelianGroup.map Sum.inl (α k) - FreeAbelianGroup.map Sum.inr (β k) := rfl

/-- Under `freeAbelianGroupSumEquiv`, `mayerVietorisRelator α β k` maps to `(α k, -β k)`. -/
@[simp] theorem freeAbelianGroupSumEquiv_mayerVietorisRelator {ιA ιB ιAB : Type*}
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) (k : ιAB) :
    freeAbelianGroupSumEquiv ιA ιB (mayerVietorisRelator α β k) = (α k, -β k) := by
  have hrel : (freeAbelianGroupSumEquiv ιA ιB).symm (α k, -β k) = mayerVietorisRelator α β k := by
    rw [freeAbelianGroupSumEquiv_symm_apply, map_neg, ← sub_eq_add_neg, mayerVietorisRelator_def]
  rw [← hrel, AddEquiv.apply_symm_apply]

/-- **Mayer--Vietoris degree-one relation matrix** on `(ιA ⊕ ιB) × ιAB`. -/
@[expose] def mayerVietorisRelationMatrix {ιA ιB ιAB : Type*}
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) :
    Matrix (ιA ⊕ ιB) ιAB ℤ :=
  Matrix.of fun r k ↦ match r with
    | Sum.inl i => FreeAbelianGroup.coeff i (α k)
    | Sum.inr j => -FreeAbelianGroup.coeff j (β k)

/-- Definitional characterization of `mayerVietorisRelationMatrix`. -/
theorem mayerVietorisRelationMatrix_def {ιA ιB ιAB : Type*}
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) :
    mayerVietorisRelationMatrix α β =
      Matrix.of (fun r k ↦ match r with
        | Sum.inl i => FreeAbelianGroup.coeff i (α k)
        | Sum.inr j => -FreeAbelianGroup.coeff j (β k)) := rfl

/-- Left-block entry of `mayerVietorisRelationMatrix`. -/
@[simp] theorem mayerVietorisRelationMatrix_inl {ιA ιB ιAB : Type*}
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) (i : ιA) (k : ιAB) :
    mayerVietorisRelationMatrix α β (Sum.inl i) k = FreeAbelianGroup.coeff i (α k) := rfl

/-- Right-block entry of `mayerVietorisRelationMatrix`. -/
@[simp] theorem mayerVietorisRelationMatrix_inr {ιA ιB ιAB : Type*}
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) (j : ιB) (k : ιAB) :
    mayerVietorisRelationMatrix α β (Sum.inr j) k = -FreeAbelianGroup.coeff j (β k) := rfl

/-- Every entry of `mayerVietorisRelationMatrix` equals `FreeAbelianGroup.coeff` of the relator. -/
@[simp] theorem coeff_mayerVietorisRelator {ιA ιB ιAB : Type*}
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) (r : ιA ⊕ ιB) (k : ιAB) :
    FreeAbelianGroup.coeff r (mayerVietorisRelator α β k) =
      mayerVietorisRelationMatrix α β r k := by
  cases r with
  | inl i =>
    rw [mayerVietorisRelator_def, map_sub, coeff_freeAbelian_map_of_inj Sum.inl Sum.inl_injective,
      coeff_freeAbelian_map_of_ne Sum.inr _ _ (fun _ ↦ Sum.inr_ne_inl), sub_zero,
      mayerVietorisRelationMatrix_inl]
  | inr j =>
    rw [mayerVietorisRelator_def, map_sub,
      coeff_freeAbelian_map_of_ne Sum.inl _ _ (fun _ ↦ Sum.inl_ne_inr),
      coeff_freeAbelian_map_of_inj Sum.inr Sum.inr_injective, zero_sub,
      mayerVietorisRelationMatrix_inr]

/-- Column expansion of `mayerVietorisRelator α β k` in the basis `ιA ⊕ ιB`. -/
theorem mayerVietorisRelator_eq_sum_matrix {ιA ιB ιAB : Type*} [Fintype ιA] [Fintype ιB]
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) (k : ιAB) :
    mayerVietorisRelator α β k =
      ∑ r : ιA ⊕ ιB, mayerVietorisRelationMatrix α β r k • FreeAbelianGroup.of r := by
  classical
  apply (FreeAbelianGroup.equivFinsupp (ιA ⊕ ιB)).injective; ext s
  change FreeAbelianGroup.coeff s (mayerVietorisRelator α β k) = FreeAbelianGroup.coeff s _
  rw [coeff_mayerVietorisRelator, map_sum]; simp [FreeAbelianGroup.coeff_of]

/-- Vanishing of `FreeAbelianGroup.lift v` on relators iff `Matrix.vecMul v M = 0`. -/
theorem mayerVietoris_vanishes_iff_vecMul {ιA ιB ιAB : Type*} [Fintype ιA] [Fintype ιB]
    (α : ιAB → FreeAbelianGroup ιA) (β : ιAB → FreeAbelianGroup ιB) (v : (ιA ⊕ ιB) → ℤ) :
    (∀ k : ιAB, FreeAbelianGroup.lift v (mayerVietorisRelator α β k) = 0) ↔
      Matrix.vecMul v (mayerVietorisRelationMatrix α β) = 0 :=
  ⟨fun h ↦ by
    ext k; have hk := h k; rw [mayerVietorisRelator_eq_sum_matrix α β k, map_sum] at hk
    simpa [Matrix.vecMul, dotProduct, mul_comm] using hk,
   fun h k ↦ by
    have hk := congr_fun h k; rw [mayerVietorisRelator_eq_sum_matrix α β k, map_sum]
    simpa [Matrix.vecMul, dotProduct, mul_comm] using hk⟩

end RelationMatrix

section VanKampenRelationMatrixBridge

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}

/-- Additive equivalence `Additive (π₁(A, x)ᵃᵇ × π₁(B, x)ᵃᵇ) ≃+ FreeAbelianGroup (ιA ⊕ ιB)`. -/
@[expose] def prodAbelianizationToFreeAddEquiv {ιA ιB : Type*} (hxA : x ∈ A) (hxB : x ∈ B)
    (eA : Additive (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩)) ≃+ FreeAbelianGroup ιA)
    (eB : Additive (Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ≃+ FreeAbelianGroup ιB) :
    Additive (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) ×
      Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ≃+ FreeAbelianGroup (ιA ⊕ ιB) :=
  AddEquiv.trans
    { toFun := fun z ↦ (Additive.ofMul z.toMul.1, Additive.ofMul z.toMul.2)
      invFun := fun p ↦ Additive.ofMul (p.1.toMul, p.2.toMul)
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    ((eA.prodCongr eB).trans (freeAbelianGroupSumEquiv ιA ιB).symm)

/-- Pointwise formula for `prodAbelianizationToFreeAddEquiv`. -/
@[simp] theorem prodAbelianizationToFreeAddEquiv_ofMul {ιA ιB : Type*} (hxA : x ∈ A) (hxB : x ∈ B)
    (eA : Additive (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩)) ≃+ FreeAbelianGroup ιA)
    (eB : Additive (Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ≃+ FreeAbelianGroup ιB)
    (u : Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩))
    (v : Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) :
    prodAbelianizationToFreeAddEquiv hxA hxB eA eB (Additive.ofMul (u, v)) =
      FreeAbelianGroup.map Sum.inl (eA (Additive.ofMul u)) +
        FreeAbelianGroup.map Sum.inr (eB (Additive.ofMul v)) := rfl

private def mulToFreeQuotHom {ιA ιB : Type*} {hxA : x ∈ A} {hxB : x ∈ B}
    (eA : Additive (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩)) ≃+ FreeAbelianGroup ιA)
    (eB : Additive (Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ≃+ FreeAbelianGroup ιB)
    (R' : AddSubgroup (FreeAbelianGroup (ιA ⊕ ιB))) :
    Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) ×
      Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩) →*
      Multiplicative (FreeAbelianGroup (ιA ⊕ ιB) ⧸ R') where
  toFun p := Multiplicative.ofAdd
    (QuotientAddGroup.mk' R' (prodAbelianizationToFreeAddEquiv hxA hxB eA eB (Additive.ofMul p)))
  map_one' := by simp
  map_mul' p q := by rw [ofMul_mul, map_add, map_add, ofAdd_add]

/-- Transport of `abelianizedVanKampenRelations` to `FreeAbelianGroup (ιA ⊕ ιB)`. -/
theorem mayerVietoris_abelianizedRelations_image {ιA ιB ιAB : Type*} (hxA : x ∈ A) (hxB : x ∈ B)
    (eA : Additive (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩)) ≃+ FreeAbelianGroup ιA)
    (eB : Additive (Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ≃+ FreeAbelianGroup ιB)
    (γ : ιAB → FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩)
    (hγ : Subgroup.closure (Set.range fun k ↦ Group.Abelianization.of (γ k)) = ⊤) :
    let α : ιAB → FreeAbelianGroup ιA := fun k ↦ eA (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        ⟨x, Set.mem_inter hxA hxB⟩ (γ k))))
    let β : ιAB → FreeAbelianGroup ιB := fun k ↦ eB (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        ⟨x, Set.mem_inter hxA hxB⟩ (γ k))))
    AddSubgroup.map (prodAbelianizationToFreeAddEquiv hxA hxB eA eB).toAddMonoidHom
        (AddSubgroup.closure (Additive.ofMul ''
          (abelianizedVanKampenRelations A B x hxA hxB :
            Set (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) ×
              Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩))))) =
      AddSubgroup.closure (Set.range (mayerVietorisRelator α β)) := by
  intro α β
  let Φ := prodAbelianizationToFreeAddEquiv hxA hxB eA eB
  let mL := Group.Abelianization.map (inclL hxA hxB)
  let mR := Group.Abelianization.map (inclR hxA hxB)
  have hΦ_k : ∀ k, Φ (Additive.ofMul (Group.Abelianization.of (inclL hxA hxB (γ k)),
      (Group.Abelianization.of (inclR hxA hxB (γ k)))⁻¹)) = mayerVietorisRelator α β k :=
    fun k ↦ by rw [prodAbelianizationToFreeAddEquiv_ofMul, ofMul_inv, map_neg, map_neg,
      ← sub_eq_add_neg]; rfl
  refine le_antisymm ?_ ?_
  · rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
    rintro _ ⟨p, hp, rfl⟩
    refine AddSubgroup.mem_comap.mpr ?_
    change Φ (Additive.ofMul p) ∈ AddSubgroup.closure (Set.range (mayerVietorisRelator α β))
    rw [abelianizedVanKampenRelations_eq_closure] at hp
    have hmem_ab : ∀ u, Φ (Additive.ofMul (mL u, (mR u)⁻¹)) ∈
        AddSubgroup.closure (Set.range (mayerVietorisRelator α β)) := fun u ↦ by
      have hu : u ∈ Subgroup.closure (Set.range fun k ↦ Group.Abelianization.of (γ k)) :=
        hγ.symm ▸ trivial
      induction hu using Subgroup.closure_induction with
      | mem _ hmk =>
        obtain ⟨k, rfl⟩ := hmk
        simpa [mL, mR, Group.Abelianization.map_of, hΦ_k k] using
          AddSubgroup.subset_closure (Set.mem_range.mpr ⟨k, rfl⟩)
      | one =>
        have h0 : (mL 1, (mR 1)⁻¹) = (1, 1) :=
          Prod.ext (map_one mL) (show (mR 1)⁻¹ = 1 by rw [map_one, inv_one])
        rw [h0]; change Φ 0 ∈ _; rw [map_zero]; exact AddSubgroup.zero_mem _
      | mul a b _ _ ha hb =>
        have hm : (mL (a * b), (mR (a * b))⁻¹) = (mL a, (mR a)⁻¹) * (mL b, (mR b)⁻¹) :=
          Prod.ext (map_mul mL a b)
            (show (mR (a * b))⁻¹ = (mR a)⁻¹ * (mR b)⁻¹ by rw [map_mul, mul_inv_rev, mul_comm])
        rw [hm, ofMul_mul, map_add]; exact AddSubgroup.add_mem _ ha hb
      | inv a _ ha =>
        have hi : (mL a⁻¹, (mR a⁻¹)⁻¹) = (mL a, (mR a)⁻¹)⁻¹ :=
          Prod.ext (map_inv mL a) (show (mR a⁻¹)⁻¹ = ((mR a)⁻¹)⁻¹ by rw [map_inv, inv_inv])
        rw [hi, ofMul_inv, map_neg]; exact AddSubgroup.neg_mem _ ha
    induction hp using Subgroup.closure_induction with
    | mem _ hz => obtain ⟨g, rfl⟩ := hz; exact hmem_ab (Group.Abelianization.of g)
    | one => simp
    | mul _ _ _ _ ha hb => rw [ofMul_mul, map_add]; exact AddSubgroup.add_mem _ ha hb
    | inv _ _ ha => rw [ofMul_inv, map_neg]; exact AddSubgroup.neg_mem _ ha
  · rw [AddSubgroup.closure_le]; rintro _ ⟨k, rfl⟩; rw [← hΦ_k k]
    exact AddSubgroup.mem_map_of_mem _ (AddSubgroup.subset_closure
      ⟨_, mem_abelianizedVanKampenRelations A B x hxA hxB (γ k), rfl⟩)

/-- Pairing equivalence between vanishing on relators and `abelianizedVanKampenRelations ≤ ker`. -/
theorem mayerVietoris_vanishes_iff_abelianizedRelations_le_ker
    {ιA ιB ιAB G : Type*} [AddCommGroup G] (hxA : x ∈ A) (hxB : x ∈ B)
    (eA : Additive (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩)) ≃+ FreeAbelianGroup ιA)
    (eB : Additive (Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ≃+ FreeAbelianGroup ιB)
    (γ : ιAB → FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩)
    (hγ : Subgroup.closure (Set.range fun k ↦ Group.Abelianization.of (γ k)) = ⊤)
    (φ : FreeAbelianGroup (ιA ⊕ ιB) →+ G) :
    let α : ιAB → FreeAbelianGroup ιA := fun k ↦ eA (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        ⟨x, Set.mem_inter hxA hxB⟩ (γ k))))
    let β : ιAB → FreeAbelianGroup ιB := fun k ↦ eB (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        ⟨x, Set.mem_inter hxA hxB⟩ (γ k))))
    let ψ : Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩) ×
        Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩) →* Multiplicative G :=
      (φ.comp (prodAbelianizationToFreeAddEquiv hxA hxB eA eB).toAddMonoidHom).toMultiplicative
    (∀ k : ιAB, φ (mayerVietorisRelator α β k) = 0) ↔
      abelianizedVanKampenRelations A B x hxA hxB ≤ ψ.ker := by
  intro α β ψ
  have him := mayerVietoris_abelianizedRelations_image hxA hxB eA eB γ hγ; dsimp only at him
  refine ⟨fun h p hp ↦ ?_, fun h k ↦ ?_⟩
  · have hle : AddSubgroup.closure (Set.range (mayerVietorisRelator α β)) ≤ φ.ker :=
      (AddSubgroup.closure_le _).2 (by rintro _ ⟨k, rfl⟩; exact h k)
    rw [MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective
    exact hle (him ▸ AddSubgroup.mem_map_of_mem _ (AddSubgroup.subset_closure ⟨p, hp, rfl⟩))
  · have hadd := congrArg Multiplicative.toAdd
      (MonoidHom.mem_ker.mp (h (mem_abelianizedVanKampenRelations A B x hxA hxB (γ k))))
    change φ (prodAbelianizationToFreeAddEquiv hxA hxB eA eB (Additive.ofMul
      (Group.Abelianization.of (inclL hxA hxB (γ k)),
        (Group.Abelianization.of (inclR hxA hxB (γ k)))⁻¹))) = 0 at hadd
    rwa [prodAbelianizationToFreeAddEquiv_ofMul, ofMul_inv, map_neg, map_neg,
      ← sub_eq_add_neg] at hadd

/-- Free abelian quotient presentation of
`Additive (Group.Abelianization (FundamentalGroup X x))`. -/
def abelianFundamentalGroupEquivFreeAbelianQuotient {ιA ιB ιAB : Type*}
    (hCover : interior A ∪ interior B = Set.univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (eA : Additive (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩)) ≃+ FreeAbelianGroup ιA)
    (eB : Additive (Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ≃+ FreeAbelianGroup ιB)
    (γ : ιAB → FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩)
    (hγ : Subgroup.closure (Set.range fun k ↦ Group.Abelianization.of (γ k)) = ⊤) :
    let α : ιAB → FreeAbelianGroup ιA := fun k ↦ eA (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        ⟨x, Set.mem_inter hxA hxB⟩ (γ k))))
    let β : ιAB → FreeAbelianGroup ιB := fun k ↦ eB (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        ⟨x, Set.mem_inter hxA hxB⟩ (γ k))))
    FreeAbelianGroup (ιA ⊕ ιB) ⧸ AddSubgroup.closure (Set.range (mayerVietorisRelator α β)) ≃+
      Additive (Group.Abelianization (FundamentalGroup X x)) := by
  intro α β
  let Φ := prodAbelianizationToFreeAddEquiv hxA hxB eA eB
  let R := abelianizedVanKampenRelations A B x hxA hxB
  let R' := AddSubgroup.closure (Set.range (mayerVietorisRelator α β))
  let q := abelianVanKampenQuotientEquiv hCover hA hB hAB hxA hxB
  have him := mayerVietoris_abelianizedRelations_image hxA hxB eA eB γ hγ; dsimp only at him
  let toFun : FreeAbelianGroup (ιA ⊕ ιB) →+ Additive (Group.Abelianization (FundamentalGroup X x))
    := (MonoidHom.toAdditive (q.toMonoidHom.comp (QuotientGroup.mk' R))).comp Φ.symm.toAddMonoidHom
  have hker_to : R' ≤ toFun.ker := by
    dsimp only [R']; rw [← him, AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
    rintro _ ⟨p, hp, rfl⟩; refine AddSubgroup.mem_comap.mpr ?_; rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (q ((QuotientGroup.mk' R) (Φ.symm (Φ (Additive.ofMul p))).toMul)) = 0
    rw [Φ.symm_apply_apply, toMul_ofMul, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff p).mpr hp, map_one, ofMul_one]
  have hker_inv : R ≤ (mulToFreeQuotHom eA eB R').ker := fun p hp ↦ by
    rw [MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective
    refine (QuotientAddGroup.eq_zero_iff (N := R') _).mpr ?_; dsimp only [R']; rw [← him]
    exact AddSubgroup.mem_map_of_mem _ (AddSubgroup.subset_closure ⟨p, hp, rfl⟩)
  let invFun : Additive (Group.Abelianization (FundamentalGroup X x)) →+
      FreeAbelianGroup (ιA ⊕ ιB) ⧸ R' :=
    { toFun := fun z ↦ Multiplicative.toAdd
        (QuotientGroup.lift R (mulToFreeQuotHom eA eB R') hker_inv (q.symm z.toMul))
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp [toMul_add] }
  refine AddMonoidHom.toAddEquiv (QuotientAddGroup.lift R' toFun hker_to) invFun ?_ ?_
  · apply QuotientAddGroup.addMonoidHom_ext; apply AddMonoidHom.ext; intro w
    obtain ⟨p, rfl⟩ := Φ.surjective w; obtain ⟨u, rfl⟩ : ∃ u, Additive.ofMul u = p := ⟨p.toMul, rfl⟩
    dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, QuotientAddGroup.mk'_apply,
      invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [QuotientAddGroup.lift_mk]
    have hto : (toFun (Φ (Additive.ofMul u))).toMul = q (QuotientGroup.mk u) := by
      change q ((QuotientGroup.mk' R) (Φ.symm (Φ (Additive.ofMul u))).toMul) = _
      rw [Φ.symm_apply_apply]; rfl
    rw [hto, q.symm_apply_apply, QuotientGroup.lift_mk]; rfl
  · apply AddMonoidHom.ext; intro z
    obtain ⟨p, hp⟩ := q.surjective z.toMul; obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective p
    dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, invFun, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    rw [← hp, q.symm_apply_apply, QuotientGroup.lift_mk]
    change QuotientAddGroup.lift R' toFun hker_to (QuotientAddGroup.mk (Φ (Additive.ofMul v))) = z
    rw [QuotientAddGroup.lift_mk]
    change Additive.ofMul (q ((QuotientGroup.mk' R) (Φ.symm (Φ (Additive.ofMul v))).toMul)) = z
    rw [Φ.symm_apply_apply, toMul_ofMul, QuotientGroup.mk'_apply, hp, ofMul_toMul]

/-- Bijection between `FundamentalGroup X x →* Multiplicative ℤ` and the left kernel of
`mayerVietorisRelationMatrix α β`. -/
def abelianFundamentalGroupHomEquivLeftKernel {ιA ιB ιAB : Type*} [Fintype ιA] [Fintype ιB]
    (hCover : interior A ∪ interior B = Set.univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (eA : Additive (Group.Abelianization (FundamentalGroup A ⟨x, hxA⟩)) ≃+ FreeAbelianGroup ιA)
    (eB : Additive (Group.Abelianization (FundamentalGroup B ⟨x, hxB⟩)) ≃+ FreeAbelianGroup ιB)
    (γ : ιAB → FundamentalGroup ↥(A ∩ B) ⟨x, Set.mem_inter hxA hxB⟩)
    (hγ : Subgroup.closure (Set.range fun k ↦ Group.Abelianization.of (γ k)) = ⊤) :
    let α : ιAB → FreeAbelianGroup ιA := fun k ↦ eA (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        ⟨x, Set.mem_inter hxA hxB⟩ (γ k))))
    let β : ιAB → FreeAbelianGroup ιB := fun k ↦ eB (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        ⟨x, Set.mem_inter hxA hxB⟩ (γ k))))
    (FundamentalGroup X x →* Multiplicative ℤ) ≃
      {v : (ιA ⊕ ιB) → ℤ // Matrix.vecMul v (mayerVietorisRelationMatrix α β) = 0} := by
  intro α β
  let E := abelianFundamentalGroupEquivFreeAbelianQuotient hCover hA hB hAB hxA hxB eA eB γ hγ
  let R' := AddSubgroup.closure (Set.range (mayerVietorisRelator α β))
  let toAddFun (φ : FundamentalGroup X x →* Multiplicative ℤ) : FreeAbelianGroup (ιA ⊕ ιB) →+ ℤ :=
    ((MonoidHom.toAdditive (Group.Abelianization.lift φ)).comp E.toAddMonoidHom).comp
      (QuotientAddGroup.mk' R')
  have hlift : ∀ φ, FreeAbelianGroup.lift (fun r ↦ toAddFun φ (FreeAbelianGroup.of r)) =
      toAddFun φ := fun φ ↦ FreeAbelianGroup.lift_ext _ _ fun r ↦ FreeAbelianGroup.lift_apply_of _ r
  have hker_toAdd : ∀ φ, Matrix.vecMul (fun r ↦ toAddFun φ (FreeAbelianGroup.of r))
      (mayerVietorisRelationMatrix α β) = 0 := fun φ ↦ by
    rw [← mayerVietoris_vanishes_iff_vecMul]; intro k; rw [hlift φ]
    change (MonoidHom.toAdditive (Group.Abelianization.lift φ))
      (E (QuotientAddGroup.mk' R' (mayerVietorisRelator α β k))) = 0
    have hz : QuotientAddGroup.mk' R' (mayerVietorisRelator α β k) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := R') _).mpr (AddSubgroup.subset_closure ⟨k, rfl⟩)
    rw [hz, map_zero, map_zero]
  let liftVec (v : {v : (ιA ⊕ ιB) → ℤ // Matrix.vecMul v (mayerVietorisRelationMatrix α β) = 0}) :
      FreeAbelianGroup (ιA ⊕ ιB) ⧸ R' →+ ℤ :=
    QuotientAddGroup.lift R' (FreeAbelianGroup.lift v.1)
      ((AddSubgroup.closure_le _).2 (by
        rintro _ ⟨k, rfl⟩; exact (mayerVietoris_vanishes_iff_vecMul α β v.1).mpr v.2 k))
  let fromVec (v : {v : (ιA ⊕ ιB) → ℤ // Matrix.vecMul v (mayerVietorisRelationMatrix α β) = 0}) :
      FundamentalGroup X x →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd
        (liftVec v (E.symm (Additive.ofMul (Group.Abelianization.of g))))
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp [ofMul_mul, ofAdd_add] }
  exact
    { toFun := fun φ ↦ ⟨fun r ↦ toAddFun φ (FreeAbelianGroup.of r), hker_toAdd φ⟩
      invFun := fromVec
      left_inv := fun φ ↦ by
        apply MonoidHom.ext; intro g; apply Multiplicative.toAdd.injective
        obtain ⟨q, hq⟩ := E.surjective (Additive.ofMul (Group.Abelianization.of g))
        obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
        have hq' := E.symm_apply_eq.mpr hq.symm
        change liftVec _ (E.symm (Additive.ofMul (Group.Abelianization.of g))) = _
        rw [hq']; dsimp only [liftVec]; rw [QuotientAddGroup.lift_mk, hlift φ]
        change (MonoidHom.toAdditive (Group.Abelianization.lift φ)) (E (QuotientAddGroup.mk w)) = _
        rw [hq]; change Additive.ofMul (Group.Abelianization.lift φ (Group.Abelianization.of g)) = _
        rw [Group.Abelianization.lift_apply_of]; rfl
      right_inv := fun v ↦ by
        ext r
        have hcomp : MonoidHom.toAdditive (Group.Abelianization.lift (fromVec v)) =
            (liftVec v).comp E.symm.toAddMonoidHom := by
          apply AddMonoidHom.ext; intro z
          obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of z
          change ((Group.Abelianization.lift (fromVec v)) (Group.Abelianization.of g)).toAdd = _
          rw [Group.Abelianization.lift_apply_of]; rfl
        change (MonoidHom.toAdditive (Group.Abelianization.lift (fromVec v)))
          (E (QuotientAddGroup.mk (FreeAbelianGroup.of r))) = v.1 r
        rw [hcomp]
        exact (congrArg (liftVec v) (E.symm_apply_apply _)).trans
          ((QuotientAddGroup.lift_mk (φ := FreeAbelianGroup.lift v.1) R' _ _).trans
            (FreeAbelianGroup.lift_apply_of _ _)) }

end VanKampenRelationMatrixBridge

section NonDegenerateWitness

/-- Left open cover piece `Set.univ ×ˢ {t | t < 3 / 4}` of `Circle × unitInterval`. -/
@[expose] def cylinderLeftSet : Set (Circle × unitInterval) :=
  Set.univ ×ˢ {t : unitInterval | (t : ℝ) < 3 / 4}

/-- Right open cover piece `Set.univ ×ˢ {t | 1 / 4 < t}` of `Circle × unitInterval`. -/
@[expose] def cylinderRightSet : Set (Circle × unitInterval) :=
  Set.univ ×ˢ {t : unitInterval | 1 / 4 < (t : ℝ)}

/-- Canonical basepoint `(1, 1/2)` in `Circle × unitInterval`. -/
@[expose] def cylinderBasepoint : Circle × unitInterval :=
  (1, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Membership of `cylinderBasepoint` in `cylinderLeftSet`. -/
@[simp] theorem cylinderBasepoint_mem_left : cylinderBasepoint ∈ cylinderLeftSet :=
  ⟨Set.mem_univ _, by norm_num [cylinderBasepoint]⟩

/-- Membership of `cylinderBasepoint` in `cylinderRightSet`. -/
@[simp] theorem cylinderBasepoint_mem_right : cylinderBasepoint ∈ cylinderRightSet :=
  ⟨Set.mem_univ _, by norm_num [cylinderBasepoint]⟩

private theorem unitInterval_sub_props (S : Set unitInterval) (I : Set ℝ)
    (hI : Convex ℝ I) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (hsub : I ⊆ Set.Icc 0 1)
    (hpre : Subtype.val ⁻¹' I = S) :
    ContractibleSpace S ∧ IsPathConnected (Set.univ ×ˢ S : Set (Circle × unitInterval)) := by
  have heq : ∀ t : unitInterval, (t : ℝ) ∈ I ↔ t ∈ S := fun t ↦ by rw [← hpre]; rfl
  let e : S ≃ₜ I :=
    { toFun := fun t ↦ ⟨(t.1 : ℝ), (heq t.1).mpr t.2⟩
      invFun := fun r ↦ ⟨⟨r.1, hsub r.2⟩, (heq ⟨r.1, hsub r.2⟩).mp r.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : ContractibleSpace I := hI.contractibleSpace ⟨t₀, ht₀⟩
  exact ⟨e.contractibleSpace, isPathConnected_univ.prod
    (hpre ▸ (hI.isPathConnected ⟨t₀, ht₀⟩).preimage_coe hsub)⟩

private theorem cylLeft_props :
    ContractibleSpace ↥{t : unitInterval | (t : ℝ) < 3 / 4} ∧ IsPathConnected cylinderLeftSet :=
  unitInterval_sub_props _ (Set.Ico 0 (3 / 4)) (convex_Ico 0 (3 / 4)) 0 (by norm_num)
    (fun _ h ↦ ⟨h.1, le_of_lt (lt_of_lt_of_le h.2 (by norm_num))⟩)
    (by ext t; exact ⟨fun h ↦ h.2, fun h ↦ ⟨t.2.1, h⟩⟩)

private theorem cylRight_props :
    ContractibleSpace ↥{t : unitInterval | 1 / 4 < (t : ℝ)} ∧ IsPathConnected cylinderRightSet :=
  unitInterval_sub_props _ (Set.Ioc (1 / 4) 1) (convex_Ioc (1 / 4) 1) 1 (by norm_num)
    (fun _ h ↦ ⟨le_of_lt (lt_of_le_of_lt (by norm_num) h.1), h.2⟩)
    (by ext t; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, t.2.2⟩⟩)

private theorem cylInter_props :
    ContractibleSpace ↥({t : unitInterval | (t : ℝ) < 3 / 4} ∩
      {t : unitInterval | 1 / 4 < (t : ℝ)}) ∧
      IsPathConnected (cylinderLeftSet ∩ cylinderRightSet) := by
  have h := unitInterval_sub_props
    ({t : unitInterval | (t : ℝ) < 3 / 4} ∩ {t : unitInterval | 1 / 4 < (t : ℝ)})
    (Set.Ioo (1 / 4) (3 / 4)) (convex_Ioo (1 / 4) (3 / 4)) (1 / 2) (by norm_num)
    (fun _ h ↦ ⟨le_of_lt (lt_of_le_of_lt (by norm_num) h.1),
      le_of_lt (lt_of_lt_of_le h.2 (by norm_num))⟩)
    (by ext t; exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩)
  rwa [cylinderLeftSet, cylinderRightSet, Set.prod_inter_prod, Set.univ_inter]

private noncomputable def cylinderSubspaceProdHomeo
    (U : Set (Circle × unitInterval)) (S : Set unitInterval)
    (hUS : ∀ p : Circle × unitInterval, p ∈ U ↔ p.2 ∈ S) : U ≃ₜ Circle × S where
  toFun p := (p.1.1, ⟨p.1.2, (hUS p.1).mp p.2⟩)
  invFun q := ⟨(q.1, q.2.1), (hUS (q.1, q.2.1)).mpr q.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private noncomputable def cylFstMulEquiv (S : Type*) [TopologicalSpace S] (t₀ : S)
    [Subsingleton (FundamentalGroup S t₀)] :
    FundamentalGroup Circle 1 × FundamentalGroup S t₀ ≃* FundamentalGroup Circle 1 where
  toFun := Prod.fst; invFun g := (g, 1)
  left_inv p := Prod.ext rfl (Subsingleton.elim 1 p.2); right_inv _ := rfl; map_mul' _ _ := rfl

private noncomputable def cylinderSubspaceEquivInt
    (U : Set (Circle × unitInterval)) (S : Set unitInterval)
    (hUS : ∀ p : Circle × unitInterval, p ∈ U ↔ p.2 ∈ S)
    (hS : ContractibleSpace S) (hbU : cylinderBasepoint ∈ U) :
    FundamentalGroup U ⟨cylinderBasepoint, hbU⟩ ≃* Multiplicative ℤ :=
  let t₀ : S := ⟨cylinderBasepoint.2, (hUS cylinderBasepoint).mp hbU⟩
  let : ContractibleSpace S := hS
  let : SimplyConnectedSpace S := SimplyConnectedSpace.ofContractible S
  ((FundamentalGroup.homeomorphMulEquivOfEq (cylinderSubspaceProdHomeo U S hUS) rfl).trans
    (FundamentalGroup.prodMulEquiv 1 t₀)).trans
    ((cylFstMulEquiv S t₀).trans (Circle.fundamentalGroupMulEquiv 1))

private theorem cylinderSubspaceEquivInt_apply
    (U : Set (Circle × unitInterval)) (S : Set unitInterval)
    (hUS : ∀ p : Circle × unitInterval, p ∈ U ↔ p.2 ∈ S)
    (hS : ContractibleSpace S) (hbU : cylinderBasepoint ∈ U)
    (γ : FundamentalGroup U ⟨cylinderBasepoint, hbU⟩) :
    cylinderSubspaceEquivInt U S hUS hS hbU γ =
      Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.map (ContinuousMap.fst.comp
        (ContinuousMap.subtypeVal U)) ⟨cylinderBasepoint, hbU⟩ γ) := by
  let t₀ : S := ⟨cylinderBasepoint.2, (hUS cylinderBasepoint).mp hbU⟩
  let e := cylinderSubspaceProdHomeo U S hUS
  have he : e ⟨cylinderBasepoint, hbU⟩ = (1, t₀) := rfl
  have hcomp : ContinuousMap.fst.comp (↑e : C(U, Circle × S)) =
      ContinuousMap.fst.comp (ContinuousMap.subtypeVal U) := by ext p; rfl
  have hb1 : (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U)) ⟨cylinderBasepoint, hbU⟩ = 1 :=
    rfl
  change Circle.fundamentalGroupMulEquiv 1 ((FundamentalGroup.prodMulEquiv (1 : Circle) t₀)
    ((FundamentalGroup.homeomorphMulEquivOfEq e he) γ)).1 = _
  rw [FundamentalGroup.prodMulEquiv_apply, FundamentalGroup.homeomorphMulEquivOfEq_apply]
  change Circle.fundamentalGroupMulEquiv 1 ((FundamentalGroup.map ContinuousMap.fst (1, t₀))
    ((FundamentalGroup.mapOfEq (↑e : C(U, Circle × S)) he) γ)) = _
  rw [← FundamentalGroup.mapOfEq_rfl ContinuousMap.fst, FundamentalGroup.mapOfEq_comp,
    FundamentalGroup.mapOfEq_congr hcomp (Eq.trans (congrArg ContinuousMap.fst he) rfl) hb1 γ]
  have hEq : ∀ (c : Circle) (hc : (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U))
        ⟨cylinderBasepoint, hbU⟩ = c),
      Circle.fundamentalGroupMulEquiv c (FundamentalGroup.mapOfEq
        (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U)) hc γ) =
      Circle.fundamentalGroupMulEquiv ((ContinuousMap.fst.comp (ContinuousMap.subtypeVal U))
        ⟨cylinderBasepoint, hbU⟩) (FundamentalGroup.map (ContinuousMap.fst.comp
        (ContinuousMap.subtypeVal U)) ⟨cylinderBasepoint, hbU⟩ γ) := by
    rintro c rfl; rw [FundamentalGroup.mapOfEq_rfl]
  exact hEq 1 hb1

private noncomputable def mulEquivIntToAbelianAddEquivFree (G : Type*) [Group G]
    (e : G ≃* Multiplicative ℤ) : Additive (Group.Abelianization G) ≃+ FreeAbelianGroup (Fin 1) :=
  let eMul := e.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  AddEquiv.trans
    { toFun := fun x ↦ (eMul x.toMul).toAdd
      invFun := fun n ↦ Additive.ofMul (eMul.symm (Multiplicative.ofAdd n))
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ by simp [toMul_add] }
    (FreeAbelianGroup.uniqueEquiv (Fin 1)).symm

private theorem mulEquivIntToAbelianAddEquivFree_one {G : Type*} [Group G]
    (e : G ≃* Multiplicative ℤ) {g : G} (hg : e g = Multiplicative.ofAdd 1) :
    mulEquivIntToAbelianAddEquivFree G e (Additive.ofMul (Group.Abelianization.of g)) =
      FreeAbelianGroup.of (0 : Fin 1) := by
  simp [mulEquivIntToAbelianAddEquivFree, Group.abelianizationCongr_of,
    Group.Abelianization.equivOfComm_symm_apply, hg, FreeAbelianGroup.uniqueEquiv]

private noncomputable def cylinderSectionInter : C(Circle, ↥(cylinderLeftSet ∩ cylinderRightSet)) :=
  ⟨fun z ↦ ⟨(z, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨Set.mem_univ _, by norm_num⟩,
    ⟨Set.mem_univ _, by norm_num⟩⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

private noncomputable def cylinderGen :
    FundamentalGroup ↥(cylinderLeftSet ∩ cylinderRightSet)
      ⟨cylinderBasepoint, Set.mem_inter cylinderBasepoint_mem_left cylinderBasepoint_mem_right⟩ :=
  FundamentalGroup.map cylinderSectionInter 1
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop))

private theorem circle_fst_comp_expLoop {Y : Type*} [TopologicalSpace Y]
    (p : C(Y, Circle)) (s : C(Circle, Y)) (hcomp : p.comp s = ContinuousMap.id Circle) :
    Circle.fundamentalGroupMulEquiv (p (s 1)) ((FundamentalGroup.map p (s 1))
      ((FundamentalGroup.map s 1) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk Circle.expLoop)))) = Multiplicative.ofAdd 1 := by
  rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp p s 1]
  have hid : ∀ q : C(Circle, Circle), q = ContinuousMap.id Circle →
      Circle.fundamentalGroupMulEquiv (q 1) (FundamentalGroup.map q 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop))) =
        Multiplicative.ofAdd 1 := by
    rintro q rfl; rw [FundamentalGroup.map_id]; exact Circle.fundamentalGroupMulEquiv_expLoop
  exact hid (p.comp s) hcomp

private theorem cylinderGen_fst_sub {U : Set (Circle × unitInterval)}
    (hsub : cylinderLeftSet ∩ cylinderRightSet ⊆ U) :
    Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.map
      (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U))
      ⟨cylinderBasepoint,
        hsub (Set.mem_inter cylinderBasepoint_mem_left cylinderBasepoint_mem_right)⟩
      (FundamentalGroup.map (ContinuousMap.inclusion hsub)
        ⟨cylinderBasepoint, Set.mem_inter cylinderBasepoint_mem_left cylinderBasepoint_mem_right⟩
        cylinderGen)) = Multiplicative.ofAdd 1 := by
  change Circle.fundamentalGroupMulEquiv 1
    ((FundamentalGroup.map (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U)) _)
      ((FundamentalGroup.map (ContinuousMap.inclusion hsub) _)
        (FundamentalGroup.map cylinderSectionInter 1 _))) = _
  rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp]
  exact circle_fst_comp_expLoop (ContinuousMap.fst.comp (ContinuousMap.subtypeVal U))
    ((ContinuousMap.inclusion hsub).comp cylinderSectionInter) (by ext z; rfl)

private theorem cylinder_cover_open_pathConnected :
    IsOpen cylinderLeftSet ∧ IsOpen cylinderRightSet ∧
      IsOpen (cylinderLeftSet ∩ cylinderRightSet) ∧
      interior cylinderLeftSet ∪ interior cylinderRightSet = Set.univ ∧
      IsPathConnected cylinderLeftSet ∧ IsPathConnected cylinderRightSet ∧
      IsPathConnected (cylinderLeftSet ∩ cylinderRightSet) := by
  have hoA : IsOpen cylinderLeftSet := isOpen_univ.prod (isOpen_Iio.preimage continuous_subtype_val)
  have hoB : IsOpen cylinderRightSet :=
    isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtype_val)
  refine ⟨hoA, hoB, hoA.inter hoB, ?_, cylLeft_props.2, cylRight_props.2, cylInter_props.2⟩
  rw [hoA.interior_eq, hoB.interior_eq]; ext ⟨_, t⟩
  exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ (lt_or_ge (t : ℝ) (3 / 4)).imp
    (fun h ↦ ⟨Set.mem_univ _, h⟩) (fun h ↦ ⟨Set.mem_univ _, lt_of_lt_of_le (by norm_num) h⟩)⟩

private theorem cylinder_vanKampenRelations_ne_bot :
    TauCeti.vanKampenRelations cylinderLeftSet cylinderRightSet cylinderBasepoint
        cylinderBasepoint_mem_left cylinderBasepoint_mem_right ≠ ⊥ ∧
      abelianizedVanKampenRelations cylinderLeftSet cylinderRightSet cylinderBasepoint
        cylinderBasepoint_mem_left cylinderBasepoint_mem_right ≠ ⊥ := by
  let ψL := (Circle.fundamentalGroupMulEquiv 1).toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.fst.comp (ContinuousMap.subtypeVal cylinderLeftSet))
      ⟨cylinderBasepoint, cylinderBasepoint_mem_left⟩)
  have hAb : abelianizedVanKampenRelations cylinderLeftSet cylinderRightSet cylinderBasepoint
      cylinderBasepoint_mem_left cylinderBasepoint_mem_right ≠ ⊥ := fun hbot ↦ by
    have hmem := mem_abelianizedVanKampenRelations cylinderLeftSet cylinderRightSet
      cylinderBasepoint cylinderBasepoint_mem_left cylinderBasepoint_mem_right cylinderGen
    rw [hbot, Subgroup.mem_bot, Prod.ext_iff] at hmem
    have h1 := congrArg (Group.Abelianization.lift ψL) hmem.1
    change Group.Abelianization.lift ψL (Group.Abelianization.of
      (inclL cylinderBasepoint_mem_left cylinderBasepoint_mem_right cylinderGen)) =
      Group.Abelianization.lift ψL 1 at h1
    rw [Group.Abelianization.lift_apply_of, map_one] at h1
    have hψL : Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.map
        (ContinuousMap.fst.comp (ContinuousMap.subtypeVal cylinderLeftSet))
        ⟨cylinderBasepoint, cylinderBasepoint_mem_left⟩
        (inclL cylinderBasepoint_mem_left cylinderBasepoint_mem_right cylinderGen)) =
        Multiplicative.ofAdd 1 := cylinderGen_fst_sub inter_subset_left
    change Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.map
      (ContinuousMap.fst.comp (ContinuousMap.subtypeVal cylinderLeftSet))
      ⟨cylinderBasepoint, cylinderBasepoint_mem_left⟩
      (inclL cylinderBasepoint_mem_left cylinderBasepoint_mem_right cylinderGen)) = 1 at h1
    rw [hψL] at h1; exact one_ne_zero (ofAdd_eq_one.mp h1)
  exact ⟨fun h ↦ hAb (by rw [abelianizedVanKampenRelations, h, Subgroup.map_bot]), hAb⟩

private theorem cylinder_abelianization_nontrivial :
    Nontrivial (Group.Abelianization
      (FundamentalGroup (Circle × unitInterval) cylinderBasepoint)) := by
  let sX : C(Circle, Circle × unitInterval) :=
    { toFun := fun z ↦ (z, ⟨1 / 2, by norm_num, by norm_num⟩)
      continuous_toFun := continuous_id.prodMk continuous_const }
  let gX : FundamentalGroup (Circle × unitInterval) cylinderBasepoint :=
    FundamentalGroup.map sX 1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop))
  let ψ := Group.Abelianization.lift ((Circle.fundamentalGroupMulEquiv 1).toMonoidHom.comp
    (FundamentalGroup.map ContinuousMap.fst cylinderBasepoint))
  refine ⟨⟨Group.Abelianization.of gX, 1, fun h1 ↦ ?_⟩⟩
  have hmap := congrArg ψ h1
  have hcirc : Circle.fundamentalGroupMulEquiv 1
      (FundamentalGroup.map ContinuousMap.fst cylinderBasepoint gX) = Multiplicative.ofAdd 1 :=
    circle_fst_comp_expLoop ContinuousMap.fst sX (by ext z; rfl)
  rw [map_one, Group.Abelianization.lift_apply_of] at hmap
  change Circle.fundamentalGroupMulEquiv 1
    (FundamentalGroup.map ContinuousMap.fst cylinderBasepoint gX) = 1 at hmap
  rw [hcirc] at hmap; exact one_ne_zero (ofAdd_eq_one.mp hmap)

/-- **Non-degenerate Mayer--Vietoris witness on `Circle × unitInterval`.** -/
private theorem cylinder_mayerVietoris_witness :
    IsOpen cylinderLeftSet ∧ IsOpen cylinderRightSet ∧
      IsOpen (cylinderLeftSet ∩ cylinderRightSet) ∧
      interior cylinderLeftSet ∪ interior cylinderRightSet = Set.univ ∧
      IsPathConnected cylinderLeftSet ∧ IsPathConnected cylinderRightSet ∧
      IsPathConnected (cylinderLeftSet ∩ cylinderRightSet) ∧
      Nontrivial (Group.Abelianization
        (FundamentalGroup (Circle × unitInterval) cylinderBasepoint)) ∧
      TauCeti.vanKampenRelations cylinderLeftSet cylinderRightSet cylinderBasepoint
        cylinderBasepoint_mem_left cylinderBasepoint_mem_right ≠ ⊥ ∧
      abelianizedVanKampenRelations cylinderLeftSet cylinderRightSet cylinderBasepoint
        cylinderBasepoint_mem_left cylinderBasepoint_mem_right ≠ ⊥ ∧
      ∃ (eA : Additive (Group.Abelianization
          (FundamentalGroup cylinderLeftSet ⟨cylinderBasepoint, cylinderBasepoint_mem_left⟩)) ≃+
            FreeAbelianGroup (Fin 1))
        (eB : Additive (Group.Abelianization
          (FundamentalGroup cylinderRightSet ⟨cylinderBasepoint, cylinderBasepoint_mem_right⟩)) ≃+
            FreeAbelianGroup (Fin 1))
        (γ : Fin 1 → FundamentalGroup ↥(cylinderLeftSet ∩ cylinderRightSet)
          ⟨cylinderBasepoint,
            Set.mem_inter cylinderBasepoint_mem_left cylinderBasepoint_mem_right⟩),
        Subgroup.closure (Set.range fun k ↦ Group.Abelianization.of (γ k)) = ⊤ ∧
          let α : Fin 1 → FreeAbelianGroup (Fin 1) := fun k ↦
            eA (Additive.ofMul (Group.Abelianization.of
              (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
                ⟨cylinderBasepoint, Set.mem_inter cylinderBasepoint_mem_left
                  cylinderBasepoint_mem_right⟩ (γ k))))
          let β : Fin 1 → FreeAbelianGroup (Fin 1) := fun k ↦
            eB (Additive.ofMul (Group.Abelianization.of
              (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
                ⟨cylinderBasepoint, Set.mem_inter cylinderBasepoint_mem_left
                  cylinderBasepoint_mem_right⟩ (γ k))))
          mayerVietorisRelationMatrix α β (Sum.inl 0) 0 = 1 ∧
            mayerVietorisRelationMatrix α β (Sum.inr 0) 0 = -1 ∧
            mayerVietorisRelationMatrix α β ≠ 0 := by
  let eFG_A := cylinderSubspaceEquivInt cylinderLeftSet {t : unitInterval | (t : ℝ) < 3 / 4}
    (fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Set.mem_univ _, h⟩⟩) cylLeft_props.1
    cylinderBasepoint_mem_left
  let eFG_B := cylinderSubspaceEquivInt cylinderRightSet {t : unitInterval | 1 / 4 < (t : ℝ)}
    (fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Set.mem_univ _, h⟩⟩) cylRight_props.1
    cylinderBasepoint_mem_right
  let eFG_AB := cylinderSubspaceEquivInt (cylinderLeftSet ∩ cylinderRightSet)
    ({t : unitInterval | (t : ℝ) < 3 / 4} ∩ {t : unitInterval | 1 / 4 < (t : ℝ)})
    (fun _ ↦ ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨Set.mem_univ _, h.1⟩, ⟨Set.mem_univ _, h.2⟩⟩⟩)
    cylInter_props.1 (Set.mem_inter cylinderBasepoint_mem_left cylinderBasepoint_mem_right)
  let eA := mulEquivIntToAbelianAddEquivFree _ eFG_A
  let eB := mulEquivIntToAbelianAddEquivFree _ eFG_B
  let γ : Fin 1 → FundamentalGroup ↥(cylinderLeftSet ∩ cylinderRightSet)
      ⟨cylinderBasepoint, Set.mem_inter cylinderBasepoint_mem_left cylinderBasepoint_mem_right⟩ :=
    fun _ ↦ cylinderGen
  have heFG_AB_g0 : eFG_AB cylinderGen = Multiplicative.ofAdd 1 := by
    rw [cylinderSubspaceEquivInt_apply]
    exact circle_fst_comp_expLoop (ContinuousMap.fst.comp
      (ContinuousMap.subtypeVal (cylinderLeftSet ∩ cylinderRightSet)))
      cylinderSectionInter (by ext z; rfl)
  have hγ_top : Subgroup.closure (Set.range fun k ↦ Group.Abelianization.of (γ k)) = ⊤ := by
    rw [eq_top_iff]; intro u _; obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of _ u
    have hgn : g = cylinderGen ^ (eFG_AB g).toAdd := by
      apply eFG_AB.injective
      rw [map_zpow, heFG_AB_g0, ← ofAdd_zsmul, zsmul_one]; exact (ofAdd_toAdd _).symm
    rw [hgn, map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨0, rfl⟩)) _
  have hα0 := mulEquivIntToAbelianAddEquivFree_one eFG_A (by
    rw [cylinderSubspaceEquivInt_apply]; exact cylinderGen_fst_sub inter_subset_left)
  have hβ0 := mulEquivIntToAbelianAddEquivFree_one eFG_B (by
    rw [cylinderSubspaceEquivInt_apply]; exact cylinderGen_fst_sub inter_subset_right)
  have hcov := cylinder_cover_open_pathConnected; have hrel := cylinder_vanKampenRelations_ne_bot
  refine ⟨hcov.1, hcov.2.1, hcov.2.2.1, hcov.2.2.2.1, hcov.2.2.2.2.1, hcov.2.2.2.2.2.1,
    hcov.2.2.2.2.2.2, cylinder_abelianization_nontrivial, hrel.1, hrel.2,
    ⟨eA, eB, γ, hγ_top, ?_, ?_, fun hzero ↦ ?_⟩⟩
  · rw [mayerVietorisRelationMatrix_inl]
    exact (congrArg (FreeAbelianGroup.coeff 0) hα0).trans (FreeAbelianGroup.coeff_of_self 0)
  · rw [mayerVietorisRelationMatrix_inr]
    exact (congrArg (fun u ↦ -FreeAbelianGroup.coeff 0 u) hβ0).trans
      (by simp [FreeAbelianGroup.coeff_of_self])
  · have h1 := congrFun (congrFun hzero (Sum.inl 0)) 0
    rw [mayerVietorisRelationMatrix_inl] at h1
    have h2 : (1 : ℤ) = 0 := (FreeAbelianGroup.coeff_of_self (0 : Fin 1)).symm.trans
      ((congrArg (FreeAbelianGroup.coeff 0) hα0).symm.trans h1)
    norm_num at h2

end NonDegenerateWitness

end PaperLib.AlgebraicTopology.VanKampenCompactSuppInterop
