/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Coalgebra.ComoduleFiltration
public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

import PaperLib.Algebra.DirectSum.Exact
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.DirectSum.Internal

/-!
# Descending Comodule Filtrations and Diagonalizable Weight Gradings

This module bridges `ℤ`-indexed descending comodule filtrations on right `R[G]`-comodules with
their internal direct-sum decompositions into weight spaces: comodule filtrations coincide with
weight-homogeneous filtrations, completeness descends to weight pieces, and quotient towers,
completions, and associated graded modules split weight-by-weight.

Main declarations in `Algebra.DiagGroupPartialActInterop`:
* `isComoduleFiltration_diagGroup_iff_isHomogeneous`, `weightPieceFiltration`,
  `isComplete_weightPieceFiltration`;
* `quotientWeightSpaceEquiv`, `quotientTowerWeightProj`, `quotientTowerWeightHom`,
  `diagComodule_descendingFiltration_tower`, `quotientTowerDirectSumEquiv`;
* `completionWeightProj`, `weightPieceCompletionIncl`, `completionEquivLim_weightPiece_compat`;
* `instComoduleGr`, `grWeightDirectSumEquiv`, `hasTrivialGradedCoaction_diagGroup_iff`,
  `diagZModTwo_filtration_witness`.

All results are proved under standard Lean axioms.
-/

public section

open CategoryTheory Opposite
open scoped DirectSum Pointwise TensorProduct

namespace Algebra.DiagGroupPartialActInterop

open Submodule (DescendingFiltration)
open TauCeti (ModuleTower Subcomodule)
open TauCeti.Comodule (weightDecomposition weightDecomposition_apply weightDecomposition_sum
  weightProj weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne weightSpace)

universe u v w

/-! ### Weight projections, decomposition, and homogeneity of comodule filtrations -/

section WeightHomogeneity

/-- Internal direct-sum decomposition of `M` into weight spaces for any `[DecidableEq G]`. -/
theorem isInternal_weightSpace (R : Type u) (G : Type w) (M : Type v) [CommSemiring R]
    [AddCommMonoid M] [Module R M] [TauCeti.Comodule R (MonoidAlgebra R G) M] [DecidableEq G] :
    DirectSum.IsInternal (weightSpace R G M) := by
  convert TauCeti.Comodule.isInternal_weightSpace R G M

/-- Canonical `DirectSum.Decomposition` instance on the weight spaces of an `R[G]`-comodule. -/
@[instance_reducible]
noncomputable def weightSpaceDecomposition (R : Type u) (G : Type w) (M : Type v) [CommSemiring R]
    [AddCommMonoid M] [Module R M] [TauCeti.Comodule R (MonoidAlgebra R G) M] [DecidableEq G] :
    DirectSum.Decomposition (weightSpace R G M) :=
  (isInternal_weightSpace R G M).chooseDecomposition

variable {R : Type u} {G : Type w} {M : Type v} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- On an `R[G]`-comodule, the `g`-th component of `DirectSum.decompose` equals `weightProj`. -/
theorem decompose_weightSpace_eq_weightProj [DecidableEq G]
    [DirectSum.Decomposition (weightSpace R G M)] (m : M) (g : G) :
    (DirectSum.decompose (weightSpace R G M) m g : M) = weightProj R G M g m := by
  induction m using DirectSum.Decomposition.inductionOn (ℳ := weightSpace R G M) with
  | zero => simp
  | @homogeneous h w =>
    by_cases hh : h = g
    · subst hh; rw [DirectSum.decompose_of_mem_same _ w.2, weightProj_of_mem w.2]
    · rw [DirectSum.decompose_of_mem_ne _ w.2 hh, weightProj_of_mem_of_ne (Ne.symm hh) w.2]
  | add _ _ hx hy =>
    simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, hx, hy]

/-- A vector belongs to `weightSpace R G M g` iff `weightProj R G M g` fixes it. -/
theorem mem_weightSpace_iff_weightProj {g : G} {v : M} :
    v ∈ weightSpace R G M g ↔ weightProj R G M g v = v :=
  ⟨fun hv ↦ weightProj_of_mem hv, fun h ↦ h ▸ weightProj_mem_weightSpace g v⟩

/-- A vector belongs to `weightSpace R G M g` iff all `weightProj` at `h ≠ g` vanish on it. -/
theorem mem_weightSpace_iff_forall_ne_weightProj {g : G} {v : M} :
    v ∈ weightSpace R G M g ↔ ∀ h : G, h ≠ g → weightProj R G M h v = 0 := by
  refine ⟨fun hv _ hne ↦ weightProj_of_mem_of_ne hne hv, fun h0 ↦ ?_⟩; classical
  have hsum := weightDecomposition_sum (R := R) (G := G) (V := M) v; rw [Finsupp.sum] at hsum
  have heq : (∑ h ∈ (weightDecomposition R G M v).support, weightDecomposition R G M v h) =
      weightProj R G M g v := by
    by_cases hg : g ∈ (weightDecomposition R G M v).support
    · rw [Finset.sum_eq_single g (fun h _ hne ↦ by rw [weightDecomposition_apply]; exact h0 h hne)
        (fun hng ↦ False.elim (hng hg)), weightDecomposition_apply]
    · rw [show weightProj R G M g v = 0 by simpa [Finsupp.mem_support_iff] using hg]
      exact Finset.sum_eq_zero fun h hh ↦ by
        rw [weightDecomposition_apply]; exact h0 h (fun heq' ↦ hg (heq' ▸ hh))
  rw [← hsum, heq]; exact weightProj_mem_weightSpace g v

/-- A submodule is weight-homogeneous iff it is stable under every weight projection. -/
theorem isHomogeneous_weightSpace_iff_mapsTo_weightProj [DecidableEq G]
    [DirectSum.Decomposition (weightSpace R G M)] (S : Submodule R M) :
    DirectSum.SetLike.IsHomogeneous (weightSpace R G M) S ↔
      ∀ g : G, Set.MapsTo (weightProj R G M g) S S := by
  simp only [DirectSum.SetLike.IsHomogeneous, Set.MapsTo, SetLike.mem_coe,
    decompose_weightSpace_eq_weightProj]

/-- A submodule `S ≤ M` satisfies subcomodule stability over `R[G]` iff every `weightProj` maps
`S` into `S`. -/
theorem subcomodule_criterion_iff_mapsTo_weightProj (S : Submodule R M) :
    (∀ ⦃m : M⦄, m ∈ S → TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G) (M := M) m ∈
      LinearMap.range (_root_.TensorProduct.map S.subtype (LinearMap.id : MonoidAlgebra R G →ₗ[R]
        MonoidAlgebra R G))) ↔ ∀ g : G, Set.MapsTo (weightProj R G M g) S S := by
  refine ⟨fun hS g _ hm ↦ TauCeti.Comodule.weightProj_mem_subcomodule
    (Subcomodule.ofSubmodule S hS) g hm, fun hmaps m hm ↦ ?_⟩; classical
  let s := (weightDecomposition R G M m).support
  refine ⟨∑ g ∈ s, (⟨weightProj R G M g m, hmaps g hm⟩ : S) ⊗ₜ[R] MonoidAlgebra.single g 1, ?_⟩
  simp only [map_sum, _root_.TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply]
  have hdecomp : weightDecomposition R G M m =
    ∑ g ∈ s, Finsupp.single g (weightProj R G M g m) := by
    conv_lhs => rw [← Finsupp.sum_single (weightDecomposition R G M m)]
    simp only [Finsupp.sum, weightDecomposition_apply, s]
  rw [TauCeti.Comodule.coact_eq_symm_weightDecomposition m, hdecomp, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦
    (TauCeti.Comodule.tensorCoeffEquiv_symm_single (R := R) (G := G) (V := M) g _).symm

/-- A submodule `S ≤ M` satisfies subcomodule stability over `R[G]` iff `S` is weight-homogeneous.
-/
theorem subcomodule_criterion_iff_isHomogeneous [DecidableEq G]
    [DirectSum.Decomposition (weightSpace R G M)] (S : Submodule R M) :
    (∀ ⦃m : M⦄, m ∈ S → TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G) (M := M) m ∈
      LinearMap.range (_root_.TensorProduct.map S.subtype (LinearMap.id : MonoidAlgebra R G →ₗ[R]
        MonoidAlgebra R G))) ↔ DirectSum.SetLike.IsHomogeneous (weightSpace R G M) S :=
  (subcomodule_criterion_iff_mapsTo_weightProj S).trans
    (isHomogeneous_weightSpace_iff_mapsTo_weightProj S).symm

end WeightHomogeneity

section FiltrationHomogeneity

variable {R : Type u} {G : Type w} {M : Type v} [CommRing R] [Monoid G] [AddCommGroup M]
  [Module R M] [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- A descending filtration `F` on an `R[G]`-comodule is a comodule filtration iff every step
`F.step n` (`n : ℕ`) is preserved by all weight projections. -/
theorem isComoduleFiltration_diagGroup_iff_mapsTo_weightProj (F : DescendingFiltration R M) :
    F.IsComoduleFiltration (MonoidAlgebra R G) ↔
      ∀ (n : ℕ) (g : G), Set.MapsTo (weightProj R G M g) (F.step n) (F.step n) := by
  rw [DescendingFiltration.isComoduleFiltration_iff]
  exact ⟨fun h n g ↦ (subcomodule_criterion_iff_mapsTo_weightProj (F.step n)).mp (h n) g,
    fun h n ↦ (subcomodule_criterion_iff_mapsTo_weightProj (F.step n)).mpr (h n)⟩

/-- **Weight-Homogeneity Characterization**: `F.IsComoduleFiltration (MonoidAlgebra R G)` holds iff
every `F.step n` (`n : ℕ`) is weight-homogeneous. -/
theorem isComoduleFiltration_diagGroup_iff_isHomogeneous (F : DescendingFiltration R M)
    [DecidableEq G] [DirectSum.Decomposition (weightSpace R G M)] :
    F.IsComoduleFiltration (MonoidAlgebra R G) ↔
      ∀ n : ℕ, DirectSum.SetLike.IsHomogeneous (weightSpace R G M) (F.step n) := by
  rw [isComoduleFiltration_diagGroup_iff_mapsTo_weightProj]
  simp only [isHomogeneous_weightSpace_iff_mapsTo_weightProj]

/-- For a nonnegative filtration `F`, `F.IsComoduleFiltration (MonoidAlgebra R G)` holds iff every
weight projection is a filtered endomorphism of `F`. -/
theorem isComoduleFiltration_diagGroup_iff_isFilteredHom {F : DescendingFiltration R M}
    (hnonneg : F.IsNonnegative) :
    F.IsComoduleFiltration (MonoidAlgebra R G) ↔
      ∀ g : G, F.IsFilteredHom F (weightProj R G M g) := by
  rw [isComoduleFiltration_diagGroup_iff_mapsTo_weightProj]
  simp only [DescendingFiltration.isFilteredHom_iff]
  refine ⟨fun h g i m hm ↦ ?_, fun h n g m hm ↦ h g (n : ℤ) hm⟩
  by_cases hi : i ≤ 0
  · rw [(DescendingFiltration.isNonnegative_iff F).mp hnonneg i hi]; exact Submodule.mem_top
  · rw [← Int.toNat_of_nonneg (le_of_not_ge hi)] at hm ⊢; exact h i.toNat g hm

/-- Every weight projection is a filtered endomorphism of a nonnegative `R[G]`-comodule
filtration. -/
theorem isFilteredHom_weightProj {F : DescendingFiltration R M} (hnonneg : F.IsNonnegative)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) :
    F.IsFilteredHom F (weightProj R G M g) :=
  (isComoduleFiltration_diagGroup_iff_isFilteredHom hnonneg).mp hF g

/-- Membership in `F.step n` (`n : ℕ`) holds iff every weight projection lies in `F.step n`. -/
theorem step_mem_iff_forall_weightProj_mem {F : DescendingFiltration R M}
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) {n : ℕ} {m : M} :
    m ∈ F.step n ↔ ∀ g : G, weightProj R G M g m ∈ F.step n := by
  refine ⟨fun hm g ↦ (isComoduleFiltration_diagGroup_iff_mapsTo_weightProj F).mp hF n g hm,
    fun hm ↦ ?_⟩; classical
  rw [← weightDecomposition_sum (R := R) (G := G) (V := M) m, Finsupp.sum]
  exact Submodule.sum_mem _ fun g _ ↦ by rw [weightDecomposition_apply]; exact hm g

/-- Each step `F.step n` (`n : ℕ`) of an `R[G]`-comodule filtration is the supremum of its
intersections with the weight spaces. -/
theorem step_eq_iSup_inf_weightSpace {F : DescendingFiltration R M}
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) :
    F.step n = ⨆ g : G, F.step n ⊓ weightSpace R G M g := by
  refine le_antisymm (fun m hm ↦ ?_) (iSup_le fun _ ↦ inf_le_left); classical
  rw [← weightDecomposition_sum (R := R) (G := G) (V := M) m, Finsupp.sum]
  refine Submodule.sum_mem _ fun g _ ↦ Submodule.mem_iSup_of_mem g ?_
  rw [weightDecomposition_apply]
  exact ⟨(isComoduleFiltration_diagGroup_iff_mapsTo_weightProj F).mp hF n g hm,
    weightProj_mem_weightSpace g m⟩

end FiltrationHomogeneity

/-! ### Weight-piece descending filtrations and descent of completeness -/

section WeightPieceFiltration

variable {R : Type u} {G : Type w} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- The descending filtration induced on `weightSpace R G M g` by pulling back `F` along
`(weightSpace R G M g).subtype`. -/
def weightPieceFiltration (F : DescendingFiltration R M) (g : G) :
    DescendingFiltration R (weightSpace R G M g) := F.comap (weightSpace R G M g).subtype

theorem weightPieceFiltration_def (F : DescendingFiltration R M) (g : G) :
    weightPieceFiltration F g = F.comap (weightSpace R G M g).subtype := (rfl)

@[simp, grind =] theorem weightPieceFiltration_step (F : DescendingFiltration R M) (g : G)
    (i : ℤ) : (weightPieceFiltration F g).step i = (F.step i).comap (weightSpace R G M g).subtype :=
  F.comap_step (weightSpace R G M g).subtype i

@[grind =] theorem mem_weightPieceFiltration_step (F : DescendingFiltration R M) (g : G) (i : ℤ)
    (v : weightSpace R G M g) : v ∈ (weightPieceFiltration F g).step i ↔ (v : M) ∈ F.step i := by
  rw [weightPieceFiltration_step, Submodule.mem_comap, Submodule.subtype_apply]

/-- Nonnegativity passes from `F` to `weightPieceFiltration F g`. -/
theorem isNonnegative_weightPieceFiltration {F : DescendingFiltration R M}
    (hnonneg : F.IsNonnegative) (g : G) : (weightPieceFiltration F g).IsNonnegative :=
      hnonneg.comap _

/-- Exhaustiveness passes from a nonnegative filtration `F` to `weightPieceFiltration F g`. -/
theorem isExhaustive_weightPieceFiltration {F : DescendingFiltration R M}
    (hnonneg : F.IsNonnegative) (g : G) : (weightPieceFiltration F g).IsExhaustive :=
  (isNonnegative_weightPieceFiltration hnonneg g).isExhaustive

/-- Separatedness passes from `F` to `weightPieceFiltration F g`. -/
theorem isSeparated_weightPieceFiltration {F : DescendingFiltration R M}
    (hsep : F.IsSeparated) (g : G) : (weightPieceFiltration F g).IsSeparated := by
  rw [DescendingFiltration.isSeparated_iff_nat, eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
  exact Subtype.ext <| F.eq_zero_of_forall_mem_step hsep fun n ↦
    (mem_weightPieceFiltration_step F g n v).mp ((Submodule.mem_iInf _).mp hv n)

/-- **Descent of Completeness to Weight Pieces**: if `F` is a complete `R[G]`-comodule filtration,
then `weightPieceFiltration F g` is complete for every `g : G`. -/
theorem isComplete_weightPieceFiltration [Monoid G] (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (hcomp : F.IsComplete) (g : G) :
    (weightPieceFiltration F g).IsComplete := by
  rw [DescendingFiltration.isComplete_iff]
  refine ⟨(weightPieceFiltration F g).toCompletion_injective_iff.mpr
      (isSeparated_weightPieceFiltration hcomp.isSeparated g), fun z ↦ ?_⟩
  let inclN (n : ℕ) := Submodule.mapQ ((weightPieceFiltration F g).step n) (F.step n)
    (weightSpace R G M g).subtype (weightPieceFiltration_step F g n).le
  let zM : F.Completion := ⟨fun n ↦ inclN n (z.1 n), (F.mem_completionSubmodule_iff _).mpr
    fun m n hmn ↦ by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (z.1 n)
      have hz := ((weightPieceFiltration F g).mem_completionSubmodule_iff _).mp z.2 m n hmn
      rw [← ha, DescendingFiltration.transition_mk] at hz; rw [← ha]
      change F.transition hmn (Submodule.Quotient.mk (a : M)) = inclN m (z.1 m)
      rw [F.transition_mk, ← hz]; rfl⟩
  obtain ⟨m, hm⟩ := (DescendingFiltration.isComplete_iff _).mp hcomp |>.2 zM
  refine ⟨⟨weightProj R G M g m, weightProj_mem_weightSpace g m⟩,
    (weightPieceFiltration F g).completion_ext fun n ↦ ?_⟩
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (z.1 n)
  rw [DescendingFiltration.eval_toCompletion, DescendingFiltration.eval_apply, ← ha,
    Submodule.Quotient.eq, mem_weightPieceFiltration_step]
  have hev := congrArg (F.eval n) hm; rw [F.eval_toCompletion, F.eval_apply] at hev
  dsimp only [zM, inclN] at hev
  rw [← ha, Submodule.mapQ_apply, Submodule.subtype_apply, Submodule.Quotient.eq] at hev
  have hproj := (isComoduleFiltration_diagGroup_iff_mapsTo_weightProj F).mp hF n g hev
  rwa [map_sub, weightProj_of_mem a.2] at hproj

end WeightPieceFiltration

/-! ### Weight-compatible quotient tower functoriality -/

section QuotientTowerWeightHom

variable {R : Type u} {G : Type w} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- Canonical inclusion `(weightPieceFiltration F g).quotientTower ⟶ F.quotientTower`. -/
def quotientTowerWeightHom (F : DescendingFiltration R M) (g : G) :
    (weightPieceFiltration F g).quotientTower ⟶ F.quotientTower where
  app n := ModuleCat.ofHom (Submodule.mapQ ((weightPieceFiltration F g).step n.unop) (F.step n.unop)
    (weightSpace R G M g).subtype (weightPieceFiltration_step F g n.unop).le)
  naturality {X Y} f := by
    rcases X with ⟨k⟩; rcases Y with ⟨n⟩
    refine ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ ?_
    have hf1 := (weightPieceFiltration F g).quotientTower.map_hom_eq_transitionOfLE f
    have hf2 := F.quotientTower.map_hom_eq_transitionOfLE f
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, hf1, hf2,
      Submodule.mkQ_apply]
    rw [DescendingFiltration.quotientTower_transitionOfLE_mk, Submodule.mapQ_apply,
      Submodule.mapQ_apply, Submodule.subtype_apply,
      DescendingFiltration.quotientTower_transitionOfLE_mk]

theorem quotientTowerWeightHom_app (F : DescendingFiltration R M) (g : G) (n : ℕ) :
    ((quotientTowerWeightHom F g).app (op n)).hom = Submodule.mapQ ((weightPieceFiltration F g).step
      n) (F.step n) (weightSpace R G M g).subtype (weightPieceFiltration_step F g n).le := (rfl)

@[simp] theorem quotientTowerWeightHom_app_mk (F : DescendingFiltration R M) (g : G) (n : ℕ)
    (v : weightSpace R G M g) :
    ((quotientTowerWeightHom F g).app (op n)).hom (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (p := F.step n) (v : M) := by
  rw [quotientTowerWeightHom_app, Submodule.mapQ_apply, Submodule.subtype_apply]

/-- Every levelwise component of `quotientTowerWeightHom F g` is injective. -/
theorem quotientTowerWeightHom_app_injective (F : DescendingFiltration R M) (g : G) (n : ℕ) :
    Function.Injective ((quotientTowerWeightHom F g).app (op n)).hom := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro q hq
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [quotientTowerWeightHom_app_mk, Submodule.Quotient.mk_eq_zero,
    ← mem_weightPieceFiltration_step F g n] at hq
  exact (Submodule.Quotient.mk_eq_zero _).mpr hq

end QuotientTowerWeightHom

private theorem directSum_sum_eval_component {R : Type u} {G : Type w} [CommSemiring R]
    [DecidableEq G] {N : G → Type*} [∀ g, AddCommMonoid (N g)] [∀ g, Module R (N g)]
    (s : Finset G) (f : ∀ g, N g) (g : G) (hg0 : g ∉ s → f g = 0) :
    (∑ h ∈ s, DirectSum.lof R G N h (f h)) g = f g := by
  rw [DirectSum.sum_apply]; by_cases hg : g ∈ s
  · rw [Finset.sum_eq_single g (fun h _ hne ↦ by
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm])
      (fun hng ↦ False.elim (hng hg)), DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · rw [hg0 hg]; exact Finset.sum_eq_zero fun h hh ↦ by
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne h g (f h) (fun heq ↦ hg (heq ▸ hh))]

section QuotientTower

variable {R : Type u} {G : Type w} {M : Type v}
variable [CommRing R] [Monoid G] [AddCommGroup M] [Module R M]
variable [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- On `M ⧸ (F.stepSubcomodule hF n).toSubmodule`, `weightProj` commutes with `Quotient.mk`. -/
@[scoped simp] theorem quotient_weightProj_mk (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) (m : M) :
    weightProj R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g
        (Submodule.Quotient.mk (p := F.step n) m) =
      Submodule.Quotient.mk (p := F.step n) (weightProj R G M g m) := by
  have hmap := (F.stepSubcomodule hF n).mkQ.map_weightProj g m
  rw [Subcomodule.mkQ_apply, Subcomodule.mkQ_apply] at hmap; exact hmap.symm

/-- The `g`-weight space of `M ⧸ (F.stepSubcomodule hF n).toSubmodule` equals the image of
`weightSpace R G M g` under `mkQ`. -/
theorem quotient_weightSpace_eq_map_mkQ (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g =
      (weightSpace R G M g).map (F.stepSubcomodule hF n).toSubmodule.mkQ := by
  refine le_antisymm ?_ ((F.stepSubcomodule hF n).mkQ.map_weightSpace_le g)
  intro q hq; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hfix := weightProj_of_mem hq
  change weightProj R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g
      (Submodule.Quotient.mk (p := F.step n) m) = Submodule.Quotient.mk (p := F.step n) m at hfix
  rw [quotient_weightProj_mk] at hfix
  exact ⟨weightProj R G M g m, weightProj_mem_weightSpace g m, hfix⟩

private noncomputable def quotientWeightIncl (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    weightSpace R G M g →ₗ[R] M ⧸ (F.stepSubcomodule hF n).toSubmodule :=
  (F.stepSubcomodule hF n).toSubmodule.mkQ.comp (weightSpace R G M g).subtype

private theorem ker_quotientWeightIncl (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    LinearMap.ker (quotientWeightIncl F hF n g) = (weightPieceFiltration F g).step n := by
  ext v; simp [LinearMap.mem_ker, quotientWeightIncl]; rfl

private theorem range_quotientWeightIncl (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    LinearMap.range (quotientWeightIncl F hF n g) =
      weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g := by
  rw [quotient_weightSpace_eq_map_mkQ, quotientWeightIncl, LinearMap.range_comp,
    Submodule.range_subtype]

/-- Canonical `R`-linear isomorphism identifying the `n`-th quotient of the `g`-weight piece with
the `g`-weight space of `M ⧸ F^n M`. -/
noncomputable def quotientWeightSpaceEquiv (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    (weightSpace R G M g ⧸ (weightPieceFiltration F g).step n) ≃ₗ[R]
      weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g :=
  (Submodule.quotEquivOfEq _ _ (ker_quotientWeightIncl F hF n g).symm).trans
    ((quotientWeightIncl F hF n g).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (range_quotientWeightIncl F hF n g)))

@[simp] theorem quotientWeightSpaceEquiv_mk (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) (v : weightSpace R G M g) :
    ((quotientWeightSpaceEquiv F hF n g (Submodule.Quotient.mk v) :
        weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g) :
        M ⧸ (F.stepSubcomodule hF n).toSubmodule) = Submodule.Quotient.mk (v : M) := by
  rw [quotientWeightSpaceEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearEquiv.coe_ofEq_apply, LinearMap.quotKerEquivRange_apply_mk]
  rfl

@[simp] theorem quotientWeightSpaceEquiv_symm_mk (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) (v : weightSpace R G M g)
    (hv : (Submodule.Quotient.mk (p := (F.stepSubcomodule hF n).toSubmodule) (v : M)) ∈
      weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g) :
    (quotientWeightSpaceEquiv F hF n g).symm ⟨Submodule.Quotient.mk (v : M), hv⟩ =
      Submodule.Quotient.mk v := by
  apply (quotientWeightSpaceEquiv F hF n g).injective; rw [LinearEquiv.apply_symm_apply]; ext1
  exact (quotientWeightSpaceEquiv_mk F hF n g v).symm

/-- The `g`-weight projection as a `ModuleTower` endomorphism of `F.quotientTower`. -/
noncomputable def quotientTowerWeightProj (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) :
    F.quotientTower ⟶ F.quotientTower where
  app n := ModuleCat.ofHom (weightProj R G (M ⧸ (F.stepSubcomodule hF n.unop).toSubmodule) g)
  naturality {X Y} f := by
    rcases X with ⟨k⟩; rcases Y with ⟨n⟩
    refine ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun m ↦ ?_
    have hf := F.quotientTower.map_hom_eq_transitionOfLE f
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hf, Submodule.mkQ_apply]
    change weightProj R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g
        (F.quotientTower.transitionOfLE (leOfHom f.unop)
          (Submodule.Quotient.mk (p := F.step k) m)) =
      F.quotientTower.transitionOfLE (leOfHom f.unop)
        (weightProj R G (M ⧸ (F.stepSubcomodule hF k).toSubmodule) g
          (Submodule.Quotient.mk (p := F.step k) m))
    rw [F.quotientTower_transitionOfLE_mk, quotient_weightProj_mk, quotient_weightProj_mk,
      F.quotientTower_transitionOfLE_mk]

theorem quotientTowerWeightProj_app (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) (n : ℕ) :
    ((quotientTowerWeightProj F hF g).app (op n)).hom =
      weightProj R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g := (rfl)

@[simp] theorem quotientTowerWeightProj_app_mk (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) (n : ℕ) (m : M) :
    ((quotientTowerWeightProj F hF g).app (op n)).hom (Submodule.Quotient.mk (p := F.step n) m) =
      Submodule.Quotient.mk (p := F.step n) (weightProj R G M g m) :=
  quotient_weightProj_mk F hF n g m

omit [Monoid G] [TauCeti.Comodule R (MonoidAlgebra R G) M] in
private theorem qt_natTrans_ext {M₁ : Type v} [AddCommGroup M₁] [Module R M₁]
    {F₁ : DescendingFiltration R M₁} {F₂ : DescendingFiltration R M}
    {α β : F₁.quotientTower ⟶ F₂.quotientTower}
    (h : ∀ (n : ℕ) (x : M₁), (α.app (op n)).hom (Submodule.Quotient.mk (p := F₁.step n) x) =
      (β.app (op n)).hom (Submodule.Quotient.mk (p := F₁.step n) x)) : α = β :=
  NatTrans.ext (funext fun ⟨n⟩ ↦ ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    LinearMap.ext fun x ↦ h n x)

@[simp] theorem quotientTowerWeightProj_idem (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) :
    quotientTowerWeightProj F hF g ≫ quotientTowerWeightProj F hF g =
      quotientTowerWeightProj F hF g :=
  qt_natTrans_ext fun n m ↦ by
    let P := ((quotientTowerWeightProj F hF g).app (op n)).hom
    change P (P (Submodule.Quotient.mk (p := F.step n) m)) =
      P (Submodule.Quotient.mk (p := F.step n) m)
    rw [quotientTowerWeightProj_app_mk, quotientTowerWeightProj_app_mk,
      TauCeti.Comodule.weightProj_weightProj_self]

@[simp] theorem quotientTowerWeightProj_comp_ne (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) {h g : G} (hne : h ≠ g) :
    quotientTowerWeightProj F hF g ≫ quotientTowerWeightProj F hF h = 0 :=
  qt_natTrans_ext fun n m ↦ by
    change ((quotientTowerWeightProj F hF h).app (op n)).hom (((quotientTowerWeightProj F hF g).app
      (op n)).hom (Submodule.Quotient.mk (p := F.step n) m)) = 0
    rw [quotientTowerWeightProj_app_mk, quotientTowerWeightProj_app_mk,
      TauCeti.Comodule.weightProj_weightProj_of_ne hne, Submodule.Quotient.mk_zero]

/-- The range of `quotientTowerWeightHom F g` at level `n` is `weightSpace R G (M ⧸ F^n M) g`. -/
theorem range_quotientTowerWeightHom_app (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) (n : ℕ) :
    LinearMap.range ((quotientTowerWeightHom F g).app (op n)).hom =
      weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule) g := by
  rw [quotientTowerWeightHom_app, Submodule.range_mapQ, Submodule.range_subtype]
  exact (quotient_weightSpace_eq_map_mkQ F hF n g).symm

@[simp] theorem quotientTowerWeightHom_comp_weightProj_self (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) :
    quotientTowerWeightHom F g ≫ quotientTowerWeightProj F hF g = quotientTowerWeightHom F g :=
  qt_natTrans_ext fun _ v ↦ by
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [quotientTowerWeightHom_app_mk, quotientTowerWeightProj_app_mk, weightProj_of_mem v.2]

@[simp] theorem quotientTowerWeightHom_comp_weightProj_ne (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) {g h : G} (hne : h ≠ g) :
    quotientTowerWeightHom F g ≫ quotientTowerWeightProj F hF h = 0 :=
  qt_natTrans_ext fun _ v ↦ by
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.app_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [quotientTowerWeightHom_app_mk, quotientTowerWeightProj_app_mk,
      weightProj_of_mem_of_ne hne v.2, Submodule.Quotient.mk_zero]

/-- **Quotient Tower Weight-Compatibility Theorem**: for an `R[G]`-comodule filtration `F`,
every step is weight-homogeneous, every quotient tower object splits internally into weight spaces,
and the transition maps intertwine `quotientTowerWeightProj` and `quotientTowerWeightHom`. -/
theorem diagComodule_descendingFiltration_tower (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) [DecidableEq G] :
    (∀ n : ℕ, let : DirectSum.Decomposition (weightSpace R G M) := weightSpaceDecomposition R G M
      DirectSum.SetLike.IsHomogeneous (weightSpace R G M) (F.step n)) ∧
    (∀ n : ℕ, DirectSum.IsInternal (weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule))) ∧
    (∀ (n : ℕ) (g : G),
      F.quotientTower.transition n ∘ₗ ((quotientTowerWeightProj F hF g).app (op (n + 1))).hom =
        ((quotientTowerWeightProj F hF g).app (op n)).hom ∘ₗ F.quotientTower.transition n) ∧
    (∀ {k n : ℕ} (hkn : k ≤ n) (g : G),
      F.quotientTower.transitionOfLE hkn ∘ₗ ((quotientTowerWeightProj F hF g).app (op n)).hom =
        ((quotientTowerWeightProj F hF g).app (op k)).hom ∘ₗ F.quotientTower.transitionOfLE hkn) ∧
    (∀ (n : ℕ) (g : G),
      F.quotientTower.transition n ∘ₗ ((quotientTowerWeightHom F g).app (op (n + 1))).hom =
        ((quotientTowerWeightHom F g).app (op n)).hom ∘ₗ
          (weightPieceFiltration F g).quotientTower.transition n) ∧
    (∀ {k n : ℕ} (hkn : k ≤ n) (g : G),
      F.quotientTower.transitionOfLE hkn ∘ₗ ((quotientTowerWeightHom F g).app (op n)).hom =
        ((quotientTowerWeightHom F g).app (op k)).hom ∘ₗ
          (weightPieceFiltration F g).quotientTower.transitionOfLE hkn) :=
  ⟨fun n ↦ let _ := weightSpaceDecomposition R G M
    (isComoduleFiltration_diagGroup_iff_isHomogeneous F).mp hF n,
   fun n ↦ isInternal_weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule),
   fun n g ↦ (F.quotientTower.app_comp_transition (quotientTowerWeightProj F hF g) n).symm,
   fun hkn g ↦ (F.quotientTower.app_comp_transitionOfLE (quotientTowerWeightProj F hF g) hkn).symm,
   fun n g ↦ (ModuleTower.app_comp_transition (quotientTowerWeightHom F g) n).symm,
   fun hkn g ↦ (ModuleTower.app_comp_transitionOfLE (quotientTowerWeightHom F g) hkn).symm⟩

/-- Canonical `R`-linear equivalence decomposing `F.quotientTower.obj (op n)` into the direct
sum of the `n`-th quotients of the weight-piece filtrations. -/
noncomputable def quotientTowerDirectSumEquiv (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] :
    F.quotientTower.obj (op n) ≃ₗ[R]
      ⨁ g : G, (weightSpace R G M g ⧸ (weightPieceFiltration F g).step n) :=
  let _ := weightSpaceDecomposition R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule)
  ((DirectSum.congrLinearEquiv fun g ↦ quotientWeightSpaceEquiv F hF n g).trans
    (DirectSum.decomposeLinearEquiv
      (weightSpace R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule))).symm).symm

@[simp] theorem quotientTowerDirectSumEquiv_symm_lof (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] (g : G)
    (v : weightSpace R G M g) :
    (quotientTowerDirectSumEquiv F hF n).symm
        (DirectSum.lof R G (fun h ↦ weightSpace R G M h ⧸ (weightPieceFiltration F h).step n) g
          (Submodule.Quotient.mk v)) = Submodule.Quotient.mk (p := F.step n) (v : M) := by
  let _ := weightSpaceDecomposition R G (M ⧸ (F.stepSubcomodule hF n).toSubmodule)
  change (DirectSum.decomposeLinearEquiv _).symm (DirectSum.congrLinearEquiv
    (fun h ↦ quotientWeightSpaceEquiv F hF n h) (DirectSum.lof R G _ g (Submodule.Quotient.mk v)))
    = Submodule.Quotient.mk (p := (F.stepSubcomodule hF n).toSubmodule) (v : M)
  rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, DirectSum.decomposeLinearEquiv_symm_lof,
    LinearEquiv.coe_toLinearMap, quotientWeightSpaceEquiv_mk]

@[simp] theorem quotientTowerDirectSumEquiv_mk_of_mem (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] {g : G}
    (v : weightSpace R G M g) :
    quotientTowerDirectSumEquiv F hF n (Submodule.Quotient.mk (p := F.step n) (v : M)) =
      DirectSum.lof R G (fun h ↦ weightSpace R G M h ⧸ (weightPieceFiltration F h).step n) g
        (Submodule.Quotient.mk v) := by
  apply (quotientTowerDirectSumEquiv F hF n).symm.injective
  rw [LinearEquiv.symm_apply_apply, quotientTowerDirectSumEquiv_symm_lof]

@[simp] theorem quotientTowerDirectSumEquiv_mk (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] (m : M) (g : G) :
    quotientTowerDirectSumEquiv F hF n (Submodule.Quotient.mk (p := F.step n) m) g =
      Submodule.Quotient.mk ⟨weightProj R G M g m, weightProj_mem_weightSpace g m⟩ := by
  classical
  have hmk : Submodule.Quotient.mk (p := F.step n) m = ∑ h ∈ (weightDecomposition R G M m).support,
      Submodule.Quotient.mk (p := F.step n) (weightProj R G M h m) := by
    conv_lhs => rw [← weightDecomposition_sum (R := R) (G := G) (V := M) m, Finsupp.sum,
      ← Submodule.mkQ_apply, map_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [Submodule.mkQ_apply, weightDecomposition_apply]
  rw [hmk, map_sum, Finset.sum_congr rfl fun h _ ↦ quotientTowerDirectSumEquiv_mk_of_mem F hF n
    ⟨weightProj R G M h m, weightProj_mem_weightSpace h m⟩]
  exact directSum_sum_eval_component _ _ g fun hg ↦ by
    have hzero : weightProj R G M g m = 0 := by simpa [Finsupp.mem_support_iff] using hg
    simp only [Submodule.Quotient.mk_eq_zero, mem_weightPieceFiltration_step, hzero,
      Submodule.zero_mem]

/-- Compatibility of `quotientTowerDirectSumEquiv` with the quotient tower transition maps. -/
theorem quotientTowerDirectSumEquiv_transition_compat (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] :
    (DirectSum.lmap fun g ↦ (weightPieceFiltration F g).quotientTower.transition n) ∘ₗ
        (quotientTowerDirectSumEquiv F hF (n + 1)).toLinearMap =
      (quotientTowerDirectSumEquiv F hF n).toLinearMap ∘ₗ F.quotientTower.transition n := by
  have heq : ((DirectSum.lmap fun g ↦ (weightPieceFiltration F g).quotientTower.transition n) ∘ₗ
      (quotientTowerDirectSumEquiv F hF (n + 1)).toLinearMap) ∘ₗ
        (quotientTowerDirectSumEquiv F hF (n + 1)).symm.toLinearMap =
      ((quotientTowerDirectSumEquiv F hF n).toLinearMap ∘ₗ F.quotientTower.transition n) ∘ₗ
        (quotientTowerDirectSumEquiv F hF (n + 1)).symm.toLinearMap := by
    refine DirectSum.linearMap_ext R fun g ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply]
    conv_lhs => rw [LinearEquiv.apply_symm_apply, DirectSum.lmap_lof,
      (weightPieceFiltration F g).quotientTower_transition_mk]
    rw [quotientTowerDirectSumEquiv_symm_lof, F.quotientTower_transition_mk,
      quotientTowerDirectSumEquiv_mk_of_mem]
  simpa [LinearMap.comp_assoc] using
    congrArg (· ∘ₗ (quotientTowerDirectSumEquiv F hF (n + 1)).toLinearMap) heq

end QuotientTower

/-! ### Completion-limit compatibility (`completionEquivLim_weightPiece_compat`) -/

section WeightPieceCompletion

variable {R : Type u} {G : Type w} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- The canonical inclusion `(weightPieceFiltration F g).Completion →ₗ[R] F.Completion`. -/
def weightPieceCompletionIncl (F : DescendingFiltration R M) (g : G) :
    (weightPieceFiltration F g).Completion →ₗ[R] F.Completion where
  toFun z := ⟨fun n ↦ ((quotientTowerWeightHom F g).app (op n)).hom (z.1 n),
    (F.mem_completionSubmodule_iff _).mpr fun m n hmn ↦ by
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (z.1 n)
      have hz := ((weightPieceFiltration F g).mem_completionSubmodule_iff _).mp z.2 m n hmn
      rw [← hv, DescendingFiltration.transition_mk] at hz
      rw [← hv, quotientTowerWeightHom_app_mk, F.transition_mk, ← hz,
        quotientTowerWeightHom_app_mk]⟩
  map_add' x y := Subtype.ext <| funext fun n ↦
    map_add ((quotientTowerWeightHom F g).app (op n)).hom (x.1 n) (y.1 n)
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by simp [RingHom.id_apply]

theorem weightPieceCompletionIncl_def (F : DescendingFiltration R M) (g : G)
    (z : (weightPieceFiltration F g).Completion) (n : ℕ) :
    (weightPieceCompletionIncl F g z).1 n =
      ((quotientTowerWeightHom F g).app (op n)).hom (z.1 n) := (rfl)

theorem eval_weightPieceCompletionIncl (F : DescendingFiltration R M) (g : G) (n : ℕ)
    (z : (weightPieceFiltration F g).Completion) :
    F.eval n (weightPieceCompletionIncl F g z) =
      ((quotientTowerWeightHom F g).app (op n)).hom ((weightPieceFiltration F g).eval n z) := by
  rw [F.eval_apply, weightPieceCompletionIncl_def, (weightPieceFiltration F g).eval_apply]

@[simp] theorem weightPieceCompletionIncl_toCompletion (F : DescendingFiltration R M) (g : G)
    (v : weightSpace R G M g) :
    weightPieceCompletionIncl F g ((weightPieceFiltration F g).toCompletion v) =
      F.toCompletion (v : M) := F.completion_ext fun _ ↦ by
  rw [eval_weightPieceCompletionIncl, DescendingFiltration.eval_toCompletion,
    DescendingFiltration.eval_toCompletion, quotientTowerWeightHom_app_mk]

/-- `weightPieceCompletionIncl F g` is injective. -/
theorem weightPieceCompletionIncl_injective (F : DescendingFiltration R M) (g : G) :
    Function.Injective (weightPieceCompletionIncl F g) := fun _ _ hxy ↦
  (weightPieceFiltration F g).completion_ext fun n ↦
    quotientTowerWeightHom_app_injective F g n <| by
      have h := congrArg (F.eval n) hxy
      rwa [eval_weightPieceCompletionIncl, eval_weightPieceCompletionIncl] at h

/-- `weightPieceCompletionIncl F g` agrees with `mapCompletion` along `weightSpace.subtype`. -/
theorem weightPieceCompletionIncl_eq_mapCompletion (F : DescendingFiltration R M) (g : G) :
    weightPieceCompletionIncl F g = (weightPieceFiltration F g).mapCompletion F
      (weightSpace R G M g).subtype ((weightPieceFiltration F g).isFilteredHom_iff F _ |>.mpr
        fun i ↦ (weightPieceFiltration_step F g i).le) := LinearMap.ext fun _ ↦
  F.completion_ext fun _ ↦ by
    rw [eval_weightPieceCompletionIncl, (weightPieceFiltration F g).eval_mapCompletion]; rfl

/-- `F.completionEquivLim` intertwines `weightPieceCompletionIncl` with `limMap`. -/
theorem completionEquivLim_weightPieceCompletionIncl (F : DescendingFiltration R M) (g : G)
    (z : (weightPieceFiltration F g).Completion) :
    F.completionEquivLim (weightPieceCompletionIncl F g z) =
      ModuleTower.limMap (quotientTowerWeightHom F g)
        ((weightPieceFiltration F g).completionEquivLim z) := F.quotientTower.lim_ext fun n ↦ by
  have hπ := LinearMap.congr_fun (ModuleTower.limπ_comp_limMap (quotientTowerWeightHom F g) n)
    ((weightPieceFiltration F g).completionEquivLim z)
  rw [F.limπ_completionEquivLim, eval_weightPieceCompletionIncl]
  simpa [LinearMap.comp_apply, (weightPieceFiltration F g).limπ_completionEquivLim] using hπ.symm

end WeightPieceCompletion

section CompletionCompat

variable {R : Type u} {G : Type w} {M : Type v} [CommRing R] [Monoid G] [AddCommGroup M]
  [Module R M] [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- The `g`-weight projection on `F.Completion`, defined levelwise without nonnegativity. -/
noncomputable def completionWeightProj (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) :
    F.Completion →ₗ[R] F.Completion where
  toFun x := ⟨fun n ↦ ((quotientTowerWeightProj F hF g).app (op n)).hom (x.1 n),
    (F.mem_completionSubmodule_iff _).mpr fun m n hmn ↦ by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
      have hx := (F.mem_completionSubmodule_iff _).mp x.2 m n hmn; rw [← ha, F.transition_mk] at hx
      rw [← ha, quotientTowerWeightProj_app_mk, F.transition_mk, ← hx,
        quotientTowerWeightProj_app_mk]⟩
  map_add' x y := Subtype.ext <| funext fun n ↦
    map_add ((quotientTowerWeightProj F hF g).app (op n)).hom (x.1 n) (y.1 n)
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by simp [RingHom.id_apply]

theorem completionWeightProj_def (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) (x : F.Completion) (n : ℕ) :
    (completionWeightProj F hF g x).1 n =
      ((quotientTowerWeightProj F hF g).app (op n)).hom (x.1 n) := (rfl)

theorem eval_completionWeightProj (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) (n : ℕ) (x : F.Completion) :
    F.eval n (completionWeightProj F hF g x) =
      ((quotientTowerWeightProj F hF g).app (op n)).hom (F.eval n x) := by
  rw [F.eval_apply, completionWeightProj_def, F.eval_apply]

@[simp] theorem completionWeightProj_toCompletion (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) (m : M) :
    completionWeightProj F hF g (F.toCompletion m) = F.toCompletion (weightProj R G M g m) :=
  F.completion_ext fun _ ↦ by
    rw [eval_completionWeightProj, F.eval_toCompletion, F.eval_toCompletion,
      quotientTowerWeightProj_app_mk]

@[simp] theorem completionWeightProj_idem (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) (x : F.Completion) :
    completionWeightProj F hF g (completionWeightProj F hF g x) = completionWeightProj F hF g x :=
  F.completion_ext fun n ↦ by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (F.eval n x)
    rw [eval_completionWeightProj, eval_completionWeightProj, ← hm, quotientTowerWeightProj_app_mk,
      quotientTowerWeightProj_app_mk, TauCeti.Comodule.weightProj_weightProj_self]

@[simp] theorem completionWeightProj_comp_ne (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) {h g : G} (hne : h ≠ g) (x : F.Completion) :
    completionWeightProj F hF h (completionWeightProj F hF g x) = 0 :=
  F.completion_ext fun n ↦ by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (F.eval n x)
    rw [eval_completionWeightProj, eval_completionWeightProj, map_zero, ← hm,
      quotientTowerWeightProj_app_mk, quotientTowerWeightProj_app_mk,
      TauCeti.Comodule.weightProj_weightProj_of_ne hne, Submodule.Quotient.mk_zero]

/-- When `F` is nonnegative, `completionWeightProj` agrees with `F.mapCompletion` on
`weightProj R G M g`. -/
theorem completionWeightProj_eq_mapCompletion {F : DescendingFiltration R M}
    (hnonneg : F.IsNonnegative) (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) :
    completionWeightProj F hF g = F.mapCompletion F (weightProj R G M g)
      (isFilteredHom_weightProj hnonneg hF g) := LinearMap.ext fun x ↦ F.completion_ext fun n ↦ by
  rw [eval_completionWeightProj, F.eval_mapCompletion]
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (F.eval n x)
  rw [← hm, Submodule.mapQ_apply, quotientTowerWeightProj_app_mk]

@[simp] theorem completionWeightProj_comp_weightPieceCompletionIncl (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G)
    (z : (weightPieceFiltration F g).Completion) :
    completionWeightProj F hF g (weightPieceCompletionIncl F g z) =
      weightPieceCompletionIncl F g z :=
  F.completion_ext fun n ↦ by
    rw [eval_completionWeightProj, eval_weightPieceCompletionIncl]
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((weightPieceFiltration F g).eval n z)
    rw [← hv, quotientTowerWeightHom_app_mk, quotientTowerWeightProj_app_mk, weightProj_of_mem v.2]

/-- On `F.Completion`, the range of `weightPieceCompletionIncl F g` equals the range of
`completionWeightProj F hF g`. -/
theorem range_weightPieceCompletionIncl_eq_range_completionWeightProj (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) :
    LinearMap.range (weightPieceCompletionIncl F g) =
      LinearMap.range (completionWeightProj F hF g) := by
  refine le_antisymm (by rintro _ ⟨z, rfl⟩; exact ⟨_,
    completionWeightProj_comp_weightPieceCompletionIncl F hF g z⟩) ?_
  rintro _ ⟨x, rfl⟩
  let liftM (n : ℕ) : M := (Submodule.Quotient.mk_surjective _ (F.eval n x)).choose
  let a (n : ℕ) : weightSpace R G M g ⧸ (weightPieceFiltration F g).step n :=
    Submodule.Quotient.mk ⟨weightProj R G M g (liftM n), weightProj_mem_weightSpace g (liftM n)⟩
  have ha (n : ℕ) : ((quotientTowerWeightHom F g).app (op n)).hom (a n) =
      F.eval n (completionWeightProj F hF g x) := by
    rw [quotientTowerWeightHom_app_mk, eval_completionWeightProj,
      ← (Submodule.Quotient.mk_surjective _ (F.eval n x)).choose_spec,
        quotientTowerWeightProj_app_mk]
  refine ⟨⟨a, ((weightPieceFiltration F g).mem_completionSubmodule_iff _).mpr fun m n hmn ↦
    quotientTowerWeightHom_app_injective F g m <| by
      rw [ha m, show ((quotientTowerWeightHom F g).app (op m)).hom
          ((weightPieceFiltration F g).transition hmn (a n)) = F.transition hmn
          (((quotientTowerWeightHom F g).app (op n)).hom (a n)) by
        dsimp only [a]; rw [DescendingFiltration.transition_mk, quotientTowerWeightHom_app_mk,
          quotientTowerWeightHom_app_mk, F.transition_mk],
        ha n, F.transition_eval hmn (completionWeightProj F hF g x)]⟩, F.completion_ext fun n ↦ ?_⟩
  rw [eval_weightPieceCompletionIncl, (weightPieceFiltration F g).eval_apply, ha n]

/-- `F.completionEquivLim` intertwines `completionWeightProj` with `limMap`. -/
theorem completionEquivLim_completionWeightProj (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) (x : F.Completion) :
    F.completionEquivLim (completionWeightProj F hF g x) =
      ModuleTower.limMap (quotientTowerWeightProj F hF g) (F.completionEquivLim x) :=
  F.quotientTower.lim_ext fun n ↦ by
    have hπ := LinearMap.congr_fun (ModuleTower.limπ_comp_limMap
      (quotientTowerWeightProj F hF g) n) (F.completionEquivLim x)
    rw [F.limπ_completionEquivLim, eval_completionWeightProj]
    simpa [LinearMap.comp_apply, F.limπ_completionEquivLim] using hπ.symm

/-- **Completion-Limit Compatibility Theorem**: `F.completionEquivLim` (and
`F.equivQuotientTowerLim` when `F` is complete) intertwines `completionWeightProj`,
`weightPieceCompletionIncl`, and the ambient weight projections/inclusions with `limMap`. -/
theorem completionEquivLim_weightPiece_compat (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (g : G) :
    (F.completionEquivLim.toLinearMap ∘ₗ completionWeightProj F hF g =
      ModuleTower.limMap (quotientTowerWeightProj F hF g) ∘ₗ F.completionEquivLim.toLinearMap) ∧
    (F.completionEquivLim.toLinearMap ∘ₗ weightPieceCompletionIncl F g =
      ModuleTower.limMap (quotientTowerWeightHom F g) ∘ₗ
        (weightPieceFiltration F g).completionEquivLim.toLinearMap) ∧
    (∀ hcomp : F.IsComplete,
      (∀ m : M, F.equivQuotientTowerLim hcomp (weightProj R G M g m) =
        ModuleTower.limMap (quotientTowerWeightProj F hF g) (F.equivQuotientTowerLim hcomp m)) ∧
      (∀ v : weightSpace R G M g, F.equivQuotientTowerLim hcomp (v : M) =
        ModuleTower.limMap (quotientTowerWeightHom F g)
          ((weightPieceFiltration F g).equivQuotientTowerLim
            (isComplete_weightPieceFiltration F hF hcomp g) v))) := by
  refine ⟨LinearMap.ext (completionEquivLim_completionWeightProj F hF g),
    LinearMap.ext (completionEquivLim_weightPieceCompletionIncl F g), fun hcomp ↦ ⟨fun m ↦ ?_,
      fun v ↦ ?_⟩⟩
  · refine F.quotientTower.lim_ext fun n ↦ ?_
    have hπ := LinearMap.congr_fun (ModuleTower.limπ_comp_limMap
      (quotientTowerWeightProj F hF g) n) (F.equivQuotientTowerLim hcomp m)
    simp only [LinearMap.comp_apply] at hπ
    rw [F.limπ_equivQuotientTowerLim, quotientTowerWeightProj_app_mk] at hπ
    rw [F.limπ_equivQuotientTowerLim]; exact hπ.symm
  · refine F.quotientTower.lim_ext fun n ↦ ?_
    have hπ := LinearMap.congr_fun (ModuleTower.limπ_comp_limMap (quotientTowerWeightHom F g) n)
      ((weightPieceFiltration F g).equivQuotientTowerLim
        (isComplete_weightPieceFiltration F hF hcomp g) v)
    simp only [LinearMap.comp_apply] at hπ
    rw [(weightPieceFiltration F g).limπ_equivQuotientTowerLim, quotientTowerWeightHom_app_mk] at hπ
    rw [F.limπ_equivQuotientTowerLim]; exact hπ.symm

end CompletionCompat

/-! ### Associated graded comodule structure and weight direct-sum splitting -/

section AssociatedGradedComodule

variable {R : Type u} {C : Type*} {M : Type v}
variable [CommRing R] [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable [AddCommGroup M] [Module R M] [TauCeti.Comodule R C M]

/-- For any comodule filtration `F` over a flat bialgebra `C`, `F.grSubmodule n` is a
`Subcomodule` of `F.stepSubcomodule hF n`. -/
@[expose]
noncomputable def grSubmoduleSubcomodule (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration C) (n : ℕ) : Subcomodule R C (F.stepSubcomodule hF n) :=
  let hsub := (F.stepSubcomodule hF (n + 1)).comap (Subcomodule.subtype (F.stepSubcomodule hF n))
  Subcomodule.ofSubmodule (F.grSubmodule n) fun x hx ↦ by
    have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hx' : x ∈ hsub := by
      rw [Subcomodule.mem_comap, Subcomodule.subtype_apply]
      change (x : M) ∈ F.step ((n + 1 : ℕ) : ℤ)
      rw [← hcast]; exact (F.mem_grSubmodule_iff n x).mp hx
    have heq : hsub.toSubmodule = F.grSubmodule n := by
      ext y; rw [Subcomodule.comap_toSubmodule, Subcomodule.subtype_toLinearMap,
        Submodule.mem_comap, F.mem_grSubmodule_iff]
      change (y : M) ∈ F.step ((n + 1 : ℕ) : ℤ) ↔ (y : M) ∈ F.step ((n : ℤ) + 1); rw [hcast]
    exact heq ▸ hsub.coact_mem hx'

@[simp] theorem grSubmoduleSubcomodule_toSubmodule (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration C) (n : ℕ) :
    (grSubmoduleSubcomodule F hF n).toSubmodule = F.grSubmodule n := (rfl)

/-- Canonical right `C`-comodule structure on `F.gr n`. -/
@[instance_reducible]
noncomputable def instComoduleGr (F : DescendingFiltration R M) (hF : F.IsComoduleFiltration C)
    (n : ℕ) : TauCeti.Comodule R C (F.gr n) :=
  Subcomodule.instComoduleQuotient (N := grSubmoduleSubcomodule F hF n)

theorem instComoduleGr_coact_grMk (F : DescendingFiltration R M) (hF : F.IsComoduleFiltration C)
    (n : ℕ) (x : F.step n) :
    let : TauCeti.Comodule R C (F.gr n) := instComoduleGr F hF n
    TauCeti.Comodule.coact (R := R) (C := C) (M := F.gr n) (F.grMk n x) =
      _root_.TensorProduct.map (F.grMk n) (LinearMap.id : C →ₗ[R] C)
        (TauCeti.Comodule.coact (R := R) (C := C) (M := F.stepSubcomodule hF n) x) := by
  let _ := instComoduleGr F hF n; rw [F.grMk_def n]
  change (grSubmoduleSubcomodule F hF n).quotientCoact (Submodule.Quotient.mk x) = _
  rw [Subcomodule.quotientCoact_mk]; rfl

/-- Canonical quotient comodule morphism `F.stepSubcomodule hF n → F.gr n`. -/
noncomputable def grMkComodHom (F : DescendingFiltration R M) (hF : F.IsComoduleFiltration C)
    (n : ℕ) :
    let : TauCeti.Comodule R C (F.gr n) := instComoduleGr F hF n
    TauCeti.Comodule.Hom R C (F.stepSubcomodule hF n) (F.gr n) :=
  let _ := instComoduleGr F hF n
  ⟨F.grMk n, LinearMap.ext fun _ ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply,
    instComoduleGr_coact_grMk]⟩

@[simp] theorem grMkComodHom_toLinearMap (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration C) (n : ℕ) :
    let : TauCeti.Comodule R C (F.gr n) := instComoduleGr F hF n
    (grMkComodHom F hF n).toLinearMap = F.grMk n := (rfl)

@[simp] theorem grMkComodHom_apply (F : DescendingFiltration R M) (hF : F.IsComoduleFiltration C)
    (n : ℕ) (x : F.step n) :
    let : TauCeti.Comodule R C (F.gr n) := instComoduleGr F hF n
    grMkComodHom F hF n x = F.grMk n x := (rfl)

/-- Canonical comodule morphism `F.gr n → M ⧸ F^{n+1} M`. -/
noncomputable def grToQuotientSuccComodHom (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration C) (n : ℕ) :
    let : TauCeti.Comodule R C (F.gr n) := instComoduleGr F hF n
    TauCeti.Comodule.Hom R C (F.gr n) (M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) :=
  let _ := instComoduleGr F hF n
  let qmap : F.gr n →ₗ[R] M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule := F.grToQuotientSucc n
  { toLinearMap := qmap
    map_coact := LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := F.grMk_surjective n q; simp only [LinearMap.comp_apply]
      change _root_.TensorProduct.map qmap LinearMap.id (TauCeti.Comodule.coact (R := R) (C := C)
          (M := F.gr n) (F.grMk n x)) = TauCeti.Comodule.coact (R := R) (C := C)
          (M := M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) (qmap (F.grMk n x))
      rw [instComoduleGr_coact_grMk, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
        show qmap ∘ₗ F.grMk n = (F.stepSubcomodule hF (n + 1)).toSubmodule.mkQ ∘ₗ
            SMulMemClass.subtype (F.stepSubcomodule hF n) from
          LinearMap.ext (F.grToQuotientSucc_grMk n),
        _root_.TensorProduct.map_comp, LinearMap.comp_apply,
        show qmap (F.grMk n x) = Submodule.Quotient.mk x.1 from F.grToQuotientSucc_grMk n x]
      change _root_.TensorProduct.map (F.stepSubcomodule hF (n + 1)).toSubmodule.mkQ LinearMap.id
          ((SMulMemClass.subtype (F.stepSubcomodule hF n)).rTensor C (TauCeti.Comodule.coact
            (R := R) (C := C) (M := F.stepSubcomodule hF n) x)) =
        (F.stepSubcomodule hF (n + 1)).quotientCoact (Submodule.Quotient.mk x.1)
      rw [Subcomodule.subtype_rTensor_coact, Subcomodule.quotientCoact_mk] }

@[simp] theorem grToQuotientSuccComodHom_toLinearMap (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration C) (n : ℕ) :
    let : TauCeti.Comodule R C (F.gr n) := instComoduleGr F hF n
    (grToQuotientSuccComodHom F hF n).toLinearMap = F.grToQuotientSucc n := (rfl)

/-- `F.grToQuotientSucc n` intertwines `instComoduleGr F hF n` and `instComoduleQuotient`. -/
theorem grToQuotientSucc_isComoduleHom (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration C) (n : ℕ) :
    let : TauCeti.Comodule R C (F.gr n) := instComoduleGr F hF n
    _root_.TensorProduct.map (F.grToQuotientSucc n) (LinearMap.id : C →ₗ[R] C) ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := C) (M := F.gr n) =
      TauCeti.Comodule.coact (R := R) (C := C)
          (M := M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) ∘ₗ F.grToQuotientSucc n :=
  let _ := instComoduleGr F hF n; (grToQuotientSuccComodHom F hF n).map_coact

end AssociatedGradedComodule

section AssociatedGradedWeightSplitting

variable {R : Type u} {G : Type w} {M : Type v} [CommRing R] [Monoid G] [AddCommGroup M]
  [Module R M] [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- The `g`-weight space of `F.gr n` equals `(weightSpace R G (F.stepSubcomodule hF n) g).map
(F.grMk n)`. -/
theorem gr_weightSpace_eq_map_grMk (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    let : TauCeti.Comodule R (MonoidAlgebra R G) (F.gr n) := instComoduleGr F hF n
    weightSpace R G (F.gr n) g = (weightSpace R G (F.stepSubcomodule hF n) g).map (F.grMk n) := by
  let _ := instComoduleGr F hF n; refine le_antisymm ?_ ((grMkComodHom F hF n).map_weightSpace_le g)
  intro q hq; obtain ⟨x, rfl⟩ := F.grMk_surjective n q
  have hproj := (grMkComodHom F hF n).map_weightProj g x
  rw [grMkComodHom_apply, grMkComodHom_apply, weightProj_of_mem hq] at hproj
  exact ⟨_, weightProj_mem_weightSpace (V := F.stepSubcomodule hF n) g x, hproj⟩

/-- The `g`-weight space of `F.gr n` is the `comap` under `F.grToQuotientSucc n` of the
`g`-weight space of `M ⧸ F^{n+1} M`. -/
theorem gr_weightSpace_eq_comap_grToQuotientSucc (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    let : TauCeti.Comodule R (MonoidAlgebra R G) (F.gr n) := instComoduleGr F hF n
    weightSpace R G (F.gr n) g = (weightSpace R G
      (M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) g).comap (F.grToQuotientSucc n) :=
  let _ := instComoduleGr F hF n
  (grToQuotientSuccComodHom F hF n).weightSpace_eq_comap_of_injective
    (F.grToQuotientSucc_injective n) g

private noncomputable def grWeightIncl (F : DescendingFiltration R M) (n : ℕ) (g : G) :
    (weightPieceFiltration F g).step n →ₗ[R] F.gr n where
  toFun x := F.grMk n ⟨x.1.1, (mem_weightPieceFiltration_step F g n x.1).mp x.2⟩
  map_add' _ _ := by rw [← (F.grMk n).map_add]; congr 1
  map_smul' _ _ := by simp only [RingHom.id_apply, ← (F.grMk n).map_smul]; congr 1

omit [Monoid G] in
private theorem ker_grWeightIncl (F : DescendingFiltration R M) (n : ℕ) (g : G) :
    LinearMap.ker (grWeightIncl F n g) = (weightPieceFiltration F g).grSubmodule n := by
  ext x; simp only [LinearMap.mem_ker, grWeightIncl, LinearMap.coe_mk, AddHom.coe_mk,
    DescendingFiltration.grMk_eq_zero_iff, DescendingFiltration.mem_grSubmodule_iff,
    mem_weightPieceFiltration_step]

private theorem range_grWeightIncl (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    let : TauCeti.Comodule R (MonoidAlgebra R G) (F.gr n) := instComoduleGr F hF n
    LinearMap.range (grWeightIncl F n g) = weightSpace R G (F.gr n) g := by
  dsimp only; let _ := instComoduleGr F hF n
  have hmap := gr_weightSpace_eq_map_grMk F hF n g; dsimp only at hmap
  rw [hmap, TauCeti.Comodule.weightSpace_subcomodule]
  ext q; simp only [LinearMap.mem_range, grWeightIncl, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.mem_map, Submodule.mem_comap]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.1.1, (mem_weightPieceFiltration_step F g n x.1).mp x.2⟩, x.1.2, hx⟩,
    fun ⟨y, hy, hyq⟩ ↦ ⟨⟨⟨y.1, hy⟩, (mem_weightPieceFiltration_step F g n ⟨y.1, hy⟩).mpr y.2⟩,
      hyq⟩⟩

/-- Canonical `R`-linear equivalence `(weightPieceFiltration F g).gr n ≃ₗ[R] weightSpace (F.gr n)
g`. -/
noncomputable def grWeightSpaceEquiv (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G) :
    (weightPieceFiltration F g).gr n ≃ₗ[R]
      (let : TauCeti.Comodule R (MonoidAlgebra R G) (F.gr n) := instComoduleGr F hF n
      weightSpace R G (F.gr n) g) :=
  (Submodule.quotEquivOfEq _ _ (ker_grWeightIncl F n g).symm).trans
    ((grWeightIncl F n g).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (range_grWeightIncl F hF n g)))

@[simp] theorem grWeightSpaceEquiv_grMk (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) (g : G)
    (x : (weightPieceFiltration F g).step n) :
    (grWeightSpaceEquiv F hF n g ((weightPieceFiltration F g).grMk n x) : F.gr n) =
      F.grMk n ⟨x.1.1, (mem_weightPieceFiltration_step F g n x.1).mp x.2⟩ := by
  rw [grWeightSpaceEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    (weightPieceFiltration F g).grMk_def n, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    LinearEquiv.coe_ofEq_apply, LinearMap.quotKerEquivRange_apply_mk]; rfl

/-- **Associated Graded Weight Direct-Sum Splitting**: for every `n : ℕ`, `F.gr n` splits into
the direct sum of `(weightPieceFiltration F g).gr n`. -/
noncomputable def grWeightDirectSumEquiv (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] :
    F.gr n ≃ₗ[R] ⨁ g : G, (weightPieceFiltration F g).gr n :=
  let _ := instComoduleGr F hF n; let _ := weightSpaceDecomposition R G (F.gr n)
  ((DirectSum.congrLinearEquiv fun g ↦ grWeightSpaceEquiv F hF n g).trans
    (DirectSum.decomposeLinearEquiv (weightSpace R G (F.gr n))).symm).symm

@[simp] theorem grWeightDirectSumEquiv_symm_lof (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] (g : G)
    (x : (weightPieceFiltration F g).step n) :
    (grWeightDirectSumEquiv F hF n).symm (DirectSum.lof R G
        (fun h ↦ (weightPieceFiltration F h).gr n) g ((weightPieceFiltration F g).grMk n x)) =
      F.grMk n ⟨x.1.1, (mem_weightPieceFiltration_step F g n x.1).mp x.2⟩ := by
  let _ := instComoduleGr F hF n; let _ := weightSpaceDecomposition R G (F.gr n)
  change (DirectSum.decomposeLinearEquiv (weightSpace R G (F.gr n))).symm
      ((DirectSum.congrLinearEquiv fun h ↦ grWeightSpaceEquiv F hF n h) (DirectSum.lof R G
        (fun h ↦ (weightPieceFiltration F h).gr n) g ((weightPieceFiltration F g).grMk n x))) = _
  rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, DirectSum.decomposeLinearEquiv_symm_lof,
    LinearEquiv.coe_toLinearMap, grWeightSpaceEquiv_grMk]

theorem grWeightDirectSumEquiv_grMk_of_mem (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] {g : G}
    (x : F.step n) (hx : (x : M) ∈ weightSpace R G M g) :
    grWeightDirectSumEquiv F hF n (F.grMk n x) = DirectSum.lof R G
        (fun h ↦ (weightPieceFiltration F h).gr n) g ((weightPieceFiltration F g).grMk n
          ⟨⟨x.1, hx⟩, (mem_weightPieceFiltration_step F g n ⟨x.1, hx⟩).mpr x.2⟩) :=
  (grWeightDirectSumEquiv F hF n).symm.injective <| by
    rw [LinearEquiv.symm_apply_apply, grWeightDirectSumEquiv_symm_lof]

@[simp] theorem grWeightDirectSumEquiv_grMk (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G]
    (x : F.step n) (g : G) :
    grWeightDirectSumEquiv F hF n (F.grMk n x) g = (weightPieceFiltration F g).grMk n
      ⟨⟨weightProj R G M g x.1, weightProj_mem_weightSpace g x.1⟩,
        (mem_weightPieceFiltration_step F g n _).mpr
          ((isComoduleFiltration_diagGroup_iff_mapsTo_weightProj F).mp hF n g x.2)⟩ := by
  classical
  have hx : F.grMk n x = ∑ h ∈ (weightDecomposition R G M x.1).support, F.grMk n ⟨weightProj R G M
      h x.1, (isComoduleFiltration_diagGroup_iff_mapsTo_weightProj F).mp hF n h x.2⟩ := by
    have hstep : x = ∑ h ∈ (weightDecomposition R G M x.1).support, (⟨weightProj R G M h x.1,
        (isComoduleFiltration_diagGroup_iff_mapsTo_weightProj F).mp hF n h x.2⟩ : F.step n) := by
      apply Subtype.ext; rw [Submodule.coe_sum]
      simpa [weightDecomposition_apply, Finsupp.sum] using
        (weightDecomposition_sum (R := R) (G := G) (V := M) x.1).symm
    conv_lhs => rw [hstep]; exact map_sum (F.grMk n) _ _
  rw [hx, map_sum, Finset.sum_congr rfl fun h _ ↦ grWeightDirectSumEquiv_grMk_of_mem F hF n ⟨_, _⟩
    (weightProj_mem_weightSpace h x.1)]
  exact directSum_sum_eval_component _ _ g fun hg ↦ by
    have hzero : weightProj R G M g x.1 = 0 := by simpa [Finsupp.mem_support_iff] using hg
    simp only [DescendingFiltration.grMk_eq_zero_iff, mem_weightPieceFiltration_step, hzero,
      Submodule.zero_mem]

/-- `F.grToQuotientSucc n` intertwines `grWeightDirectSumEquiv` and `quotientTowerDirectSumEquiv`.
-/
theorem grToQuotientSucc_weight_compat (F : DescendingFiltration R M)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) (n : ℕ) [DecidableEq G] :
    (quotientTowerDirectSumEquiv F hF (n + 1)).toLinearMap ∘ₗ F.grToQuotientSucc n =
      (DirectSum.lmap fun g ↦ (weightPieceFiltration F g).grToQuotientSucc n) ∘ₗ
        (grWeightDirectSumEquiv F hF n).toLinearMap := by
  have heq : ((quotientTowerDirectSumEquiv F hF (n + 1)).toLinearMap ∘ₗ F.grToQuotientSucc n) ∘ₗ
      (grWeightDirectSumEquiv F hF n).symm.toLinearMap =
      ((DirectSum.lmap fun g ↦ (weightPieceFiltration F g).grToQuotientSucc n) ∘ₗ
        (grWeightDirectSumEquiv F hF n).toLinearMap) ∘ₗ
          (grWeightDirectSumEquiv F hF n).symm.toLinearMap := by
    refine DirectSum.linearMap_ext R fun g ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← (weightPieceFiltration F g).grMk_def n]
    conv_rhs => rw [LinearEquiv.apply_symm_apply, DirectSum.lmap_lof,
      (weightPieceFiltration F g).grToQuotientSucc_grMk]
    rw [grWeightDirectSumEquiv_symm_lof, F.grToQuotientSucc_grMk,
      quotientTowerDirectSumEquiv_mk_of_mem]; rfl
  simpa [LinearMap.comp_assoc] using congrArg (· ∘ₗ (grWeightDirectSumEquiv F hF n).toLinearMap) heq

end AssociatedGradedWeightSplitting

/-- The weightwise associated graded short exact sequences remain exact after taking direct sums.
-/
theorem exact_grWeight_transition {R : Type u} (G : Type w) {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] [TauCeti.Comodule R (MonoidAlgebra R G) M]
    (F : DescendingFiltration R M) (n : ℕ) :
    Function.Exact
      (DirectSum.lmap fun g : G ↦ (weightPieceFiltration F g).grToQuotientSucc n)
      (DirectSum.lmap fun g : G ↦ (weightPieceFiltration F g).quotientTower.transition n) := by
  classical
  have htr (g : G) : ((weightPieceFiltration F g).quotientTower.transition n).toAddMonoidHom =
      ((weightPieceFiltration F g).transition (Nat.le_succ n)).toAddMonoidHom :=
    AddMonoidHom.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [LinearMap.toAddMonoidHom_coe,
        (weightPieceFiltration F g).quotientTower_transition_mk,
        (weightPieceFiltration F g).transition_mk]
  rw [show ⇑(DirectSum.lmap fun g : G ↦ (weightPieceFiltration F g).grToQuotientSucc n) =
      DirectSum.map fun g : G ↦ ((weightPieceFiltration F g).grToQuotientSucc n).toAddMonoidHom from
      funext fun x ↦ DirectSum.lmap_eq_map _ x,
    show ⇑(DirectSum.lmap fun g : G ↦ (weightPieceFiltration F g).quotientTower.transition n) =
      DirectSum.map fun g : G ↦
        ((weightPieceFiltration F g).quotientTower.transition n).toAddMonoidHom
      from funext fun x ↦ DirectSum.lmap_eq_map _ x]
  simp_rw [htr]; rw [DirectSum.exact_map_iff]
  exact fun g ↦ (weightPieceFiltration F g).exact_grToQuotientSucc_transition n

/-! ### Trivial graded coaction criterion and corestriction bridge -/

section TrivialGradedCriterion

variable {R : Type u} {G : Type w} {M : Type v}
variable [CommRing R] [Monoid G] [AddCommGroup M] [Module R M]
variable [TauCeti.Comodule R (MonoidAlgebra R G) M]

/-- **Trivial Graded Coaction Criterion**: `F` has trivial graded coaction iff every nontrivial
weight space `g ≠ 1` in `F.step n` drops into `F.step (n + 1)`. -/
theorem hasTrivialGradedCoaction_diagGroup_iff {F : DescendingFiltration R M}
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) :
    F.HasTrivialGradedCoaction (MonoidAlgebra R G) ↔
      ∀ (n : ℕ) (g : G), g ≠ 1 → F.step n ⊓ weightSpace R G M g ≤ F.step (n + 1) := by
  rw [DescendingFiltration.hasTrivialGradedCoaction_iff]
  refine ⟨fun htriv n g hne m hm ↦ ?_, fun hdrop n m hm ↦ ?_⟩
  · have heq := htriv n hm.1; rw [TauCeti.Comodule.mem_weightSpace.mp hm.2] at heq
    change (F.step (n + 1)).mkQ m ⊗ₜ[R] MonoidAlgebra.single g (1 : R) =
      (F.step (n + 1)).mkQ m ⊗ₜ[R] (1 : MonoidAlgebra R G) at heq
    have hc := congrArg (LinearMap.tensorComponent (R := R) (M := M ⧸ F.step (n + 1))
      (TauCeti.Comodule.monoidCoeff R G g)) heq; classical
    simp only [LinearMap.tensorComponent_tmul, TauCeti.Comodule.monoidCoeff_apply,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_smul] at hc
    rwa [Finsupp.single_eq_of_ne hne, zero_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hc
  · classical
    have hsum := weightDecomposition_sum (R := R) (G := G) (V := M) m; rw [Finsupp.sum] at hsum
    conv_lhs => rw [← hsum]
    conv_rhs => rw [← hsum]
    simp only [map_sum, TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [weightDecomposition_apply]
    have hstep := (isComoduleFiltration_diagGroup_iff_mapsTo_weightProj F).mp hF n g hm
    have hwt := weightProj_mem_weightSpace (R := R) (G := G) (V := M) g m
    rw [TauCeti.Comodule.mem_weightSpace.mp hwt]
    by_cases hg : g = 1
    · subst hg; change (F.step (n + 1)).mkQ _ ⊗ₜ[R] MonoidAlgebra.single (1 : G) (1 : R) =
        (F.step (n + 1)).mkQ _ ⊗ₜ[R] (1 : MonoidAlgebra R G); rw [MonoidAlgebra.one_def]
    · have hq0 : (F.step (n + 1)).mkQ (weightProj R G M g m) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hdrop n g hg ⟨hstep, hwt⟩)
      change (F.step (n + 1)).mkQ _ ⊗ₜ[R] MonoidAlgebra.single g (1 : R) =
        (F.step (n + 1)).mkQ _ ⊗ₜ[R] (1 : MonoidAlgebra R G)
      rw [hq0, TensorProduct.zero_tmul, TensorProduct.zero_tmul]

/-- Characterization of `HasTrivialGradedCoaction` via subsingleton `(weightPieceFiltration F g).gr
n` for `g ≠ 1`. -/
theorem hasTrivialGradedCoaction_diagGroup_iff_subsingleton_gr {F : DescendingFiltration R M}
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G)) :
    F.HasTrivialGradedCoaction (MonoidAlgebra R G) ↔
      ∀ (n : ℕ) (g : G), g ≠ 1 → Subsingleton ((weightPieceFiltration F g).gr n) := by
  rw [hasTrivialGradedCoaction_diagGroup_iff hF]
  refine forall_congr' fun n ↦ forall_congr' fun g ↦ forall_congr' fun _ ↦ ?_
  have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun hsub m ⟨hmn, hmw⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]; change x - y ∈ (weightPieceFiltration F g).grSubmodule n
    rw [DescendingFiltration.mem_grSubmodule_iff, mem_weightPieceFiltration_step, hcast]
    exact h ⟨(mem_weightPieceFiltration_step F g n (x - y).1).mp (x - y).2, (x - y).1.2⟩
  · have h0 : Submodule.Quotient.mk (p := (weightPieceFiltration F g).grSubmodule n)
        ⟨⟨m, hmw⟩, (mem_weightPieceFiltration_step F g n ⟨m, hmw⟩).mpr hmn⟩ = 0 :=
      @Subsingleton.elim _ hsub _ 0
    rwa [Submodule.Quotient.mk_eq_zero, DescendingFiltration.mem_grSubmodule_iff,
      mem_weightPieceFiltration_step, hcast] at h0

/-- If `F` is nonnegative, separated, and has trivial graded coaction, then `weightSpace R G M g
= ⊥` for all `g ≠ 1`. -/
theorem weightSpace_eq_bot_of_hasTrivialGradedCoaction {F : DescendingFiltration R M}
    (hnonneg : F.IsNonnegative) (hsep : F.IsSeparated)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G))
    (htriv : F.HasTrivialGradedCoaction (MonoidAlgebra R G)) {g : G} (hg : g ≠ 1) :
    weightSpace R G M g = ⊥ := by
  rw [eq_bot_iff]; intro m hm; rw [Submodule.mem_bot]
  refine F.eq_zero_of_forall_mem_step hsep fun n ↦ ?_
  induction n with
  | zero => change m ∈ F.step 0; rw [hnonneg.step_zero]; exact Submodule.mem_top
  | succ n ih => exact (hasTrivialGradedCoaction_diagGroup_iff hF).mp htriv n g hg ⟨ih, hm⟩

/-- Consequently, a comodule admitting a nonnegative separated `R[G]`-comodule filtration with
trivial associated graded coaction has trivial coaction globally. -/
theorem coact_eq_tmul_one_of_hasTrivialGradedCoaction {F : DescendingFiltration R M}
    (hnonneg : F.IsNonnegative) (hsep : F.IsSeparated)
    (hF : F.IsComoduleFiltration (MonoidAlgebra R G))
    (htriv : F.HasTrivialGradedCoaction (MonoidAlgebra R G)) (m : M) :
    TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G) m =
      m ⊗ₜ[R] (1 : MonoidAlgebra R G) := by
  classical
  have hm1 : m ∈ weightSpace R G M (1 : G) := by
    let _ := weightSpaceDecomposition R G M
    exact TauCeti.DirectSum.mem_of_forall_ne_eq_bot
      (fun _ hg ↦ weightSpace_eq_bot_of_hasTrivialGradedCoaction hnonneg hsep hF htriv hg) m
  simpa [MonoidAlgebra.one_def] using TauCeti.Comodule.mem_weightSpace.mp hm1

end TrivialGradedCriterion

section CorestrictionBridge

variable {R : Type u} {C : Type*} {G : Type w} {M : Type v}
variable [CommRing R] [Semiring C] [Bialgebra R C] [Monoid G]
variable [AddCommGroup M] [Module R M] [TauCeti.Comodule R C M]

/-- Corestricting a `C`-comodule filtration along `π : C →ₗc[R] R[G]` yields an `R[G]`-comodule
filtration. -/
theorem isComoduleFiltration_corestrict (F : DescendingFiltration R M)
    (π : C →ₗc[R] MonoidAlgebra R G) (hF : F.IsComoduleFiltration C) :
    let : TauCeti.Comodule R (MonoidAlgebra R G) M := TauCeti.Comodule.Corestrict (M := M) π
    F.IsComoduleFiltration (MonoidAlgebra R G) := by
  let _ := TauCeti.Comodule.Corestrict (M := M) π
  rw [DescendingFiltration.isComoduleFiltration_iff (C := MonoidAlgebra R G)]; intro n m hm
  obtain ⟨t, ht⟩ := (DescendingFiltration.isComoduleFiltration_iff (C := C) F).mp hF n hm
  refine ⟨_root_.TensorProduct.map LinearMap.id π.toLinearMap t, ?_⟩
  rw [TauCeti.Comodule.corestrict_coact, TauCeti.Comodule.corestrictCoact_eq_lTensor,
    LinearMap.comp_apply, LinearMap.lTensor, ← ht, ← LinearMap.comp_apply,
    ← _root_.TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
  symm; rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
    LinearMap.comp_id]

/-- Every step `F.step n` (`n : ℕ`) of a `C`-comodule filtration is homogeneous with respect to
`TauCeti.DiagonalizableGroup.weightSpace M π`. -/
theorem isHomogeneous_diagonalizableWeightSpace_of_isComoduleFiltration
    (F : DescendingFiltration R M) (π : C →ₗc[R] MonoidAlgebra R G)
    (hF : F.IsComoduleFiltration C) [DecidableEq G]
    [hdec : DirectSum.Decomposition (TauCeti.DiagonalizableGroup.weightSpace M π)] (n : ℕ) :
    DirectSum.SetLike.IsHomogeneous (TauCeti.DiagonalizableGroup.weightSpace M π) (F.step n) := by
  let _ := TauCeti.Comodule.Corestrict (M := M) π
  have heq : TauCeti.DiagonalizableGroup.weightSpace M π = weightSpace R G M :=
    funext fun x ↦ TauCeti.DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace M π x
  revert hdec; rw [heq]; intro _
  exact (isComoduleFiltration_diagGroup_iff_isHomogeneous F).mp
    (isComoduleFiltration_corestrict F π hF) n

/-- Corestricting along `π : C →ₐc[R] R[G]` preserves `HasTrivialGradedCoaction`. -/
theorem hasTrivialGradedCoaction_corestrict (F : DescendingFiltration R M)
    (π : C →ₐc[R] MonoidAlgebra R G) (htriv : F.HasTrivialGradedCoaction C) :
    let : TauCeti.Comodule R (MonoidAlgebra R G) M :=
      TauCeti.Comodule.Corestrict (M := M) π.toCoalgHom
    F.HasTrivialGradedCoaction (MonoidAlgebra R G) := by
  let _ := TauCeti.Comodule.Corestrict (M := M) π.toCoalgHom
  rw [DescendingFiltration.hasTrivialGradedCoaction_iff (C := MonoidAlgebra R G)]; intro n m hm
  have h1 := congrArg (_root_.TensorProduct.map LinearMap.id π.toLinearMap)
    ((DescendingFiltration.hasTrivialGradedCoaction_iff (C := C) F).mp htriv n hm)
  rw [TauCeti.Comodule.corestrict_coact, TauCeti.Comodule.corestrictCoact_eq_lTensor,
    LinearMap.comp_apply, LinearMap.lTensor, ← LinearMap.comp_apply,
    ← _root_.TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, LinearMap.comp_id,
    LinearMap.id_comp, _root_.TensorProduct.map_tmul, LinearMap.id_apply] at h1
  rwa [show π.toLinearMap 1 = 1 from map_one π] at h1

/-- If `F` is nonnegative, separated, and has trivial graded coaction over `C`, then all
nontrivial corestricted weight spaces vanish. -/
theorem diagonalizableWeightSpace_eq_bot_of_hasTrivialGradedCoaction
    {F : DescendingFiltration R M} (π : C →ₐc[R] MonoidAlgebra R G)
    (hnonneg : F.IsNonnegative) (hsep : F.IsSeparated) (hF : F.IsComoduleFiltration C)
    (htriv : F.HasTrivialGradedCoaction C) {g : G} (hg : g ≠ 1) :
    TauCeti.DiagonalizableGroup.weightSpace M π.toCoalgHom g = ⊥ := by
  let _ := TauCeti.Comodule.Corestrict (M := M) π.toCoalgHom
  rw [TauCeti.DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace]
  exact weightSpace_eq_bot_of_hasTrivialGradedCoaction hnonneg hsep
    (isComoduleFiltration_corestrict F π.toCoalgHom hF)
    (hasTrivialGradedCoaction_corestrict F π htriv) hg

end CorestrictionBridge

/-! ### Concrete nontrivial witnesses on `ℤ[Multiplicative (ZMod 2)]` -/

section ConcreteWitness

/-- The order-2 cyclic group written multiplicatively. -/
abbrev diagZModTwoGrp : Type := Multiplicative (ZMod 2)

/-- The group algebra `ℤ[Multiplicative (ZMod 2)]` as a right comodule over itself. -/
abbrev diagZModTwoAlg : Type := MonoidAlgebra ℤ diagZModTwoGrp

/-- The unique nontrivial character of `Multiplicative (ZMod 2)`. -/
def diagZModTwoNontrivChar : diagZModTwoGrp := Multiplicative.ofAdd (1 : ZMod 2)

theorem diagZModTwoNontrivChar_ne_one : diagZModTwoNontrivChar ≠ 1 := fun h ↦
  one_ne_zero (Multiplicative.ofAdd.injective h)

/-- Finite-step complete comodule filtration on `ℤ[Multiplicative (ZMod 2)]`. -/
noncomputable def diagZModTwoFiniteFiltration : DescendingFiltration ℤ diagZModTwoAlg where
  step i := if i ≤ 0 then ⊤
    else if i = 1 then weightSpace ℤ diagZModTwoGrp diagZModTwoAlg 1 else ⊥
  antitone' _ _ hij := by
    dsimp only; split_ifs <;> first | exact le_top | exact le_rfl | exact bot_le | omega

@[simp] theorem diagZModTwoFiniteFiltration_step_zero :
    diagZModTwoFiniteFiltration.step 0 = ⊤ := by simp [diagZModTwoFiniteFiltration]

@[simp] theorem diagZModTwoFiniteFiltration_step_one :
    diagZModTwoFiniteFiltration.step 1 = weightSpace ℤ diagZModTwoGrp diagZModTwoAlg 1 := by
  simp [diagZModTwoFiniteFiltration]

theorem diagZModTwoFiniteFiltration_step_add_two (n : ℕ) :
    diagZModTwoFiniteFiltration.step (n + 2 : ℕ) = ⊥ := by
  dsimp [diagZModTwoFiniteFiltration]; split_ifs <;> first | omega | rfl

/-- The `2`-adic descending filtration on `ℤ[Multiplicative (ZMod 2)]`. -/
noncomputable def diagZModTwoAdicFiltration : DescendingFiltration ℤ diagZModTwoAlg :=
  DescendingFiltration.ofIdealPow (Ideal.span {(2 : ℤ)}) diagZModTwoAlg

theorem diagZModTwoAdicFiltration_def : diagZModTwoAdicFiltration =
    DescendingFiltration.ofIdealPow (Ideal.span {(2 : ℤ)}) diagZModTwoAlg := (rfl)

@[simp] theorem diagZModTwoAdicFiltration_step_nat (n : ℕ) :
    diagZModTwoAdicFiltration.step n = (2 : ℤ) ^ n • (⊤ : Submodule ℤ diagZModTwoAlg) := by
  rw [diagZModTwoAdicFiltration_def, DescendingFiltration.ofIdealPow_step_nat,
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]

/-- Non-homogeneous `ℤ`-submodule spanned by `1 + single g₁ 1`. -/
noncomputable def diagZModTwoNonHomogSubmodule : Submodule ℤ diagZModTwoAlg :=
  Submodule.span ℤ {(1 : diagZModTwoAlg) + MonoidAlgebra.single diagZModTwoNontrivChar (1 : ℤ)}

/-- Non-homogeneous descending filtration whose positive steps equal
`diagZModTwoNonHomogSubmodule`. -/
noncomputable def diagZModTwoNonHomogFiltration : DescendingFiltration ℤ diagZModTwoAlg where
  step i := if i ≤ 0 then ⊤ else diagZModTwoNonHomogSubmodule
  antitone' _ _ hij := by dsimp only; split_ifs <;> first | exact le_top | exact le_rfl | omega

@[simp] theorem diagZModTwoNonHomogFiltration_step_one :
    diagZModTwoNonHomogFiltration.step 1 = diagZModTwoNonHomogSubmodule := by
  simp [diagZModTwoNonHomogFiltration]

private theorem single_mem_diagZModTwo_weightSpace (g : diagZModTwoGrp) :
    MonoidAlgebra.single g (1 : ℤ) ∈ weightSpace ℤ diagZModTwoGrp diagZModTwoAlg g := by
  rw [TauCeti.Comodule.mem_weightSpace, TauCeti.Comodule.instSelf_coact]; simp

private theorem single_nontriv_not_mem_wt1 :
    MonoidAlgebra.single diagZModTwoNontrivChar (1 : ℤ) ∉
      weightSpace ℤ diagZModTwoGrp diagZModTwoAlg 1 := by
  intro hm; have hp := weightProj_of_mem_of_ne diagZModTwoNontrivChar_ne_one hm
  rw [weightProj_of_mem (single_mem_diagZModTwo_weightSpace diagZModTwoNontrivChar)] at hp
  have hc := congrArg (fun a : diagZModTwoAlg ↦ a.coeff diagZModTwoNontrivChar) hp; simp at hc

private theorem diagZModTwoFinite_isComodule :
    diagZModTwoFiniteFiltration.IsComoduleFiltration diagZModTwoAlg := by
  rw [isComoduleFiltration_diagGroup_iff_mapsTo_weightProj]; rintro (_ | _ | n) g m hm
  · rw [show diagZModTwoFiniteFiltration.step (0 : ℕ) = ⊤ from
      diagZModTwoFiniteFiltration_step_zero]; exact Submodule.mem_top
  · change m ∈ diagZModTwoFiniteFiltration.step 1 at hm
    change _ ∈ diagZModTwoFiniteFiltration.step 1; rw [diagZModTwoFiniteFiltration_step_one] at hm ⊢
    by_cases hg : g = 1
    · subst hg; rwa [weightProj_of_mem hm]
    · rw [weightProj_of_mem_of_ne hg hm]; exact Submodule.zero_mem _
  · change m ∈ diagZModTwoFiniteFiltration.step ((n : ℕ) + 2 : ℕ) at hm
    change _ ∈ diagZModTwoFiniteFiltration.step ((n : ℕ) + 2 : ℕ)
    rw [diagZModTwoFiniteFiltration_step_add_two, Submodule.mem_bot] at hm ⊢; subst hm; simp

private theorem diagZModTwoAdic_isSeparated : diagZModTwoAdicFiltration.IsSeparated := by
  rw [DescendingFiltration.isSeparated_iff_nat, eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  ext g; rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]; by_contra hne
  have hm := (Submodule.mem_iInf _).mp hx (x.coeff g).natAbs
  rw [diagZModTwoAdicFiltration_step_nat, Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨b, -, hb⟩ := hm
  have hc := congrArg (fun a : diagZModTwoAlg ↦ a.coeff g) hb
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hc
  have hdvd : ((2 ^ (x.coeff g).natAbs : ℕ) : ℤ) ∣ x.coeff g := ⟨b.coeff g, by simpa using hc.symm⟩
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd))
    (not_le.mpr Nat.lt_two_pow_self)

private theorem diagZModTwoAdic_not_isComplete : ¬ diagZModTwoAdicFiltration.IsComplete := by
  intro hcomp; have hcop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  choose a b hab using fun n : ℕ ↦ hcop.pow_right (n := n)
  let u : diagZModTwoAdicFiltration.Completion :=
    ⟨fun n ↦ Submodule.Quotient.mk (a n • (1 : diagZModTwoAlg)),
      (diagZModTwoAdicFiltration.mem_completionSubmodule_iff _).mpr fun m n hmn ↦ by
        rw [DescendingFiltration.transition_mk, Submodule.Quotient.eq,
          diagZModTwoAdicFiltration_step_nat, Submodule.mem_smul_pointwise_iff_exists]
        have hpow : (2 : ℤ) ^ n = (2 : ℤ) ^ m * (2 : ℤ) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        refine ⟨(a m * (b m - (2 : ℤ) ^ (n - m) * b n) +
          b m * (a n - a m)) • 1, Submodule.mem_top, ?_⟩
        rw [← sub_smul, smul_smul]; congr 1
        linear_combination -a m * (hab n - hab m - b n * hpow) + (a n - a m) * hab m⟩
  obtain ⟨z, hz⟩ := (DescendingFiltration.isComplete_iff _).mp hcomp |>.2 u
  have h3z : (3 : ℤ) • z = 1 :=
    (diagZModTwoAdicFiltration.toCompletion_injective_iff.mpr diagZModTwoAdic_isSeparated) <|
      DescendingFiltration.completion_ext fun n ↦ by
        rw [map_smul, hz, map_smul, DescendingFiltration.eval_toCompletion,
          DescendingFiltration.eval_apply]
        change (3 : ℤ) • Submodule.Quotient.mk (a n • (1 : diagZModTwoAlg)) =
          Submodule.Quotient.mk 1
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
          diagZModTwoAdicFiltration_step_nat, Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨(-b n) • (1 : diagZModTwoAlg), Submodule.mem_top, ?_⟩
        rw [show (3 : ℤ) • (a n • (1 : diagZModTwoAlg)) - 1 =
          ((3 : ℤ) * a n - 1) • (1 : diagZModTwoAlg) by rw [smul_smul, sub_smul, one_smul],
          smul_smul]; congr 1; linear_combination -hab n
  have hc := congrArg (fun p : diagZModTwoAlg ↦ p.coeff 1) h3z
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc; omega

private lemma diagZModTwoNonHomog_not_maps :
    ¬ Set.MapsTo (weightProj ℤ diagZModTwoGrp diagZModTwoAlg 1)
      diagZModTwoNonHomogSubmodule diagZModTwoNonHomogSubmodule := by
  have h1wt : (1 : diagZModTwoAlg) ∈ weightSpace ℤ diagZModTwoGrp diagZModTwoAlg 1 := by
    rw [MonoidAlgebra.one_def]; exact single_mem_diagZModTwo_weightSpace 1
  have hg1wt := single_mem_diagZModTwo_weightSpace diagZModTwoNontrivChar
  intro hm; have hp := hm (Submodule.subset_span rfl)
  rw [show weightProj ℤ diagZModTwoGrp diagZModTwoAlg 1
      ((1 : diagZModTwoAlg) + MonoidAlgebra.single diagZModTwoNontrivChar 1) = 1 by
    rw [map_add, weightProj_of_mem h1wt,
      weightProj_of_mem_of_ne diagZModTwoNontrivChar_ne_one.symm hg1wt, add_zero]] at hp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp
  have hg := congrArg (fun a : diagZModTwoAlg ↦ a.coeff diagZModTwoNontrivChar) hc
  simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, smul_add, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_smul, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne diagZModTwoNontrivChar_ne_one, Finsupp.single_eq_same, smul_eq_mul,
    mul_zero, mul_one, zero_add] at hg
  have h1 := congrArg (fun a : diagZModTwoAlg ↦ a.coeff 1) hc
  simp only [hg, zero_smul, MonoidAlgebra.one_def, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  exact zero_ne_one h1

/-- Finite-step complete witness on `ℤ[Multiplicative (ZMod 2)]` with nontrivial `gr 0`, `gr 1`
and nontrivial graded coaction. -/
theorem diagZModTwoFinite_witness :
    Nontrivial (diagZModTwoFiniteFiltration.gr 0) ∧
    Nontrivial (diagZModTwoFiniteFiltration.gr 1) ∧
    diagZModTwoFiniteFiltration.IsNonnegative ∧
    diagZModTwoFiniteFiltration.IsComoduleFiltration diagZModTwoAlg ∧
    diagZModTwoFiniteFiltration.IsComplete ∧
    ¬ diagZModTwoFiniteFiltration.HasTrivialGradedCoaction diagZModTwoAlg := by
  have h1wt : (1 : diagZModTwoAlg) ∈ weightSpace ℤ diagZModTwoGrp diagZModTwoAlg 1 := by
    rw [MonoidAlgebra.one_def]; exact single_mem_diagZModTwo_weightSpace 1
  have hg1wt := single_mem_diagZModTwo_weightSpace diagZModTwoNontrivChar
  refine ⟨⟨⟨diagZModTwoFiniteFiltration.grMk 0 ⟨MonoidAlgebra.single diagZModTwoNontrivChar 1,
      by simp⟩, 0, fun h ↦ ?_⟩⟩,
    ⟨⟨diagZModTwoFiniteFiltration.grMk 1 ⟨1,
      by rw [diagZModTwoFiniteFiltration_step_one]; exact h1wt⟩,
      0, fun h ↦ ?_⟩⟩,
    (DescendingFiltration.isNonnegative_iff _).mpr fun _ _ ↦ by
      dsimp [diagZModTwoFiniteFiltration]; split_ifs; rfl,
    diagZModTwoFinite_isComodule,
    DescendingFiltration.isComplete_of_step_eq_bot (N := 2)
      (diagZModTwoFiniteFiltration_step_add_two 0), fun ht ↦ ?_⟩
  · rw [DescendingFiltration.grMk_eq_zero_iff] at h
    change _ ∈ diagZModTwoFiniteFiltration.step 1 at h
    rw [diagZModTwoFiniteFiltration_step_one] at h; exact single_nontriv_not_mem_wt1 h
  · rw [DescendingFiltration.grMk_eq_zero_iff] at h
    change (1 : diagZModTwoAlg) ∈ diagZModTwoFiniteFiltration.step (0 + 2 : ℕ) at h
    rw [diagZModTwoFiniteFiltration_step_add_two, Submodule.mem_bot] at h; exact one_ne_zero h
  · have hm := (hasTrivialGradedCoaction_diagGroup_iff diagZModTwoFinite_isComodule).mp ht 0
      diagZModTwoNontrivChar diagZModTwoNontrivChar_ne_one ⟨by
        rw [show diagZModTwoFiniteFiltration.step (0 : ℕ) = ⊤ from
          diagZModTwoFiniteFiltration_step_zero]; exact Submodule.mem_top, hg1wt⟩
    change _ ∈ diagZModTwoFiniteFiltration.step 1 at hm
    rw [diagZModTwoFiniteFiltration_step_one] at hm; exact single_nontriv_not_mem_wt1 hm

/-- Separated, non-complete `2`-adic comodule filtration witness on `ℤ[Multiplicative (ZMod 2)]`.
-/
theorem diagZModTwoAdic_witness :
    diagZModTwoAdicFiltration.IsNonnegative ∧
    diagZModTwoAdicFiltration.IsComoduleFiltration diagZModTwoAlg ∧
    diagZModTwoAdicFiltration.IsSeparated ∧ ¬ diagZModTwoAdicFiltration.IsComplete := by
  refine ⟨DescendingFiltration.isNonnegative_ofIdealPow _ _, ?_, diagZModTwoAdic_isSeparated,
    diagZModTwoAdic_not_isComplete⟩
  rw [isComoduleFiltration_diagGroup_iff_mapsTo_weightProj]; intro n g m hm
  change m ∈ diagZModTwoAdicFiltration.step n at hm; change _ ∈ diagZModTwoAdicFiltration.step n
  rw [diagZModTwoAdicFiltration_step_nat, Submodule.mem_smul_pointwise_iff_exists] at hm ⊢
  rcases hm with ⟨b, _, rfl⟩
  exact ⟨weightProj ℤ diagZModTwoGrp diagZModTwoAlg g b, Submodule.mem_top, (map_smul _ _ _).symm⟩

/-- **Concrete Nontrivial Witness**: on `M = ℤ[Multiplicative (ZMod 2)]`, separates complete
finite-step, separated non-complete `2`-adic, and non-homogeneous filtrations. -/
theorem diagZModTwo_filtration_witness :
    Nontrivial diagZModTwoAlg ∧
    diagZModTwoFiniteFiltration.IsComoduleFiltration diagZModTwoAlg ∧
    diagZModTwoFiniteFiltration.IsComplete ∧
    ¬ diagZModTwoFiniteFiltration.HasTrivialGradedCoaction diagZModTwoAlg ∧
    diagZModTwoAdicFiltration.IsComoduleFiltration diagZModTwoAlg ∧
    ¬ diagZModTwoAdicFiltration.IsComplete ∧
    ¬ diagZModTwoNonHomogFiltration.IsComoduleFiltration diagZModTwoAlg :=
  ⟨inferInstance, diagZModTwoFinite_witness.2.2.2.1, diagZModTwoFinite_witness.2.2.2.2.1,
   diagZModTwoFinite_witness.2.2.2.2.2, diagZModTwoAdic_witness.2.1, diagZModTwoAdic_witness.2.2.2,
   fun hbad ↦ diagZModTwoNonHomog_not_maps <| by
     simpa [diagZModTwoNonHomogFiltration_step_one] using
       (isComoduleFiltration_diagGroup_iff_mapsTo_weightProj diagZModTwoNonHomogFiltration).mp
         hbad 1 1⟩

end ConcreteWitness

end Algebra.DiagGroupPartialActInterop
