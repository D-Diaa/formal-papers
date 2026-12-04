/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Basic
public import PaperLib.Order.Partition.Mobius
public import Mathlib.Order.Cover

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Braid Arrangement Flats, Partition Covers, and Björner's R-Labeling

Canonical order isomorphism between the intersection lattice `Flat (braidCentral K ℓ)` of the
coordinate braid arrangement over an arbitrary field `K` and the finite partition lattice
`Finpartition (Finset.univ : Finset (Fin ℓ))`, together with the rank-block identity
`X.rank + #P.parts = ℓ`, covering characterizations via two-block merging, and Björner's
$R$-labeling on finite partition intervals.

## Main declarations

- **Braid flats and partition lattice**: `HyperplaneArrangement.braidFlatSetoid`,
  `HyperplaneArrangement.braidSubarrangement`,
  `HyperplaneArrangement.braidFlatOrderIsoFinpartition`,
  `HyperplaneArrangement.braidFlatOrderIsoFinpartition_ofHyperplane`,
  `HyperplaneArrangement.rank_braidFlat_add_card_parts`,
  `HyperplaneArrangement.rank_braidFlat_eq_card_sub`.
- **Covering relations and unique block merging**: `Finpartition.union_notMem_parts`,
  `Finpartition.parts_sdiff_parts_mergeParts`, `Finpartition.mergeParts_sdiff_parts`,
  `Finpartition.exists_unique_mergeParts_of_covBy`.
- **Block minima and Björner's R-labeling**: `Finpartition.blockMinSet_anti`,
  `Finpartition.blockMinSet_mergeParts`, `Finpartition.blockMinSet_sdiff_mergeParts`,
  `Finpartition.card_blockMinSet_sdiff_eq_of_le`, `Finpartition.bjornerLabel`,
  `Finpartition.bjornerLabelNat`, `Finpartition.IsMaximalChainIcc`,
  `Finpartition.chainLabels`, `Finpartition.chainLabelsNat`,
  `Finpartition.chainLabels_nodup_of_isMaximalChainIcc`,
  `Finpartition.chainLabels_toFinset_of_isMaximalChainIcc`,
  `Finpartition.existsUnique_rising_chain_Icc`, `Finpartition.existsUnique_rising_finChain_Icc`,
  `Finpartition.image_chainLabelsNat_bot_top`.
- **Witnesses**: `HyperplaneArrangement.braidFlatOrderIsoFinpartition_fin_three`.
-/

public section

namespace HyperplaneArrangement

open Finset
open scoped LinearAlgebra.Projectivization
open PaperLib.Projectivization (hyperplane hyperplane_mk)

section BraidFlats

/-- Equivalence relation on `Fin ℓ` induced by a braid flat `X : Flat (braidCentral K ℓ)`:
`i` and `j` are related iff `x i = x j` for every `x ∈ X.subspace`. -/
def braidFlatSetoid {K : Type*} [Field K] {ℓ : ℕ} (X : Flat (braidCentral K ℓ)) :
    Setoid (Fin ℓ) where
  r i j := ∀ x ∈ X.subspace, x i = x j
  iseqv :=
    ⟨fun _ _ _ ↦ rfl,
      fun h x hx ↦ (h x hx).symm,
      fun h₁ h₂ x hx ↦ (h₁ x hx).trans (h₂ x hx)⟩

/-- Definitional characterization of `braidFlatSetoid`. -/
theorem braidFlatSetoid_rel {K : Type*} [Field K] {ℓ : ℕ} (X : Flat (braidCentral K ℓ))
    {i j : Fin ℓ} : (braidFlatSetoid X).r i j ↔ ∀ x ∈ X.subspace, x i = x j :=
  Iff.rfl

/-- The subarrangement of `braidCentral K ℓ` consisting of hyperplanes `x i - x j = 0` (`i < j`)
whose endpoints `i, j` lie in the same block of `P`. -/
noncomputable def braidSubarrangement (K : Type*) [Field K] {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ))) :
    Finset (ℙ K (Module.Dual K (Fin ℓ → K))) := by
  classical
  exact (Finset.univ.filter fun p : {p : Fin ℓ × Fin ℓ // p.1 < p.2} ↦
    p.1.2 ∈ P.part p.1.1).image fun p ↦
      Projectivization.mk K (braidForm K p.1.1 p.1.2) (braidForm_ne_zero K p.2.ne)

/-- Definitional formula for `braidSubarrangement`. -/
lemma braidSubarrangement_def (K : Type*) [Field K] {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ)))
    [DecidableEq (ℙ K (Module.Dual K (Fin ℓ → K)))] :
    braidSubarrangement K P =
      (Finset.univ.filter fun p : {p : Fin ℓ × Fin ℓ // p.1 < p.2} ↦
        p.1.2 ∈ P.part p.1.1).image fun p ↦
          Projectivization.mk K (braidForm K p.1.1 p.1.2) (braidForm_ne_zero K p.2.ne) := by
  classical ext H; simp [braidSubarrangement]

/-- Membership characterization for `braidSubarrangement K P`. -/
@[simp, grind =]
theorem mem_braidSubarrangement_iff (K : Type*) [Field K] {ℓ : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin ℓ))}
    {H : ℙ K (Module.Dual K (Fin ℓ → K))} :
    H ∈ braidSubarrangement K P ↔
      ∃ i j : Fin ℓ, ∃ (hij : i < j), j ∈ P.part i ∧
        Projectivization.mk K (braidForm K i j) (braidForm_ne_zero K hij.ne) = H := by
  classical simp [braidSubarrangement, Subtype.exists, Prod.exists]

/-- Every partition-induced braid subarrangement is a subset of `braidCentral K ℓ`. -/
theorem braidSubarrangement_subset_braidCentral (K : Type*) [Field K] {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ))) :
    braidSubarrangement K P ⊆ braidCentral K ℓ := fun _ hH ↦ by
  obtain ⟨i, j, hij, -, rfl⟩ := (mem_braidSubarrangement_iff K).mp hH
  exact (mem_braidCentral_iff K).mpr ⟨i, j, hij, rfl⟩

/-- A vector `x : Fin ℓ → K` lies in the center of `braidSubarrangement K P` iff `x` is constant
on each block of `P`. -/
theorem mem_center_braidSubarrangement_iff (K : Type*) [Field K] {ℓ : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin ℓ))} {x : Fin ℓ → K} :
    x ∈ center (braidSubarrangement K P) ↔ ∀ i j : Fin ℓ, j ∈ P.part i → x i = x j := by
  rw [mem_center_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h H hH ↦ ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hm := h _ ((mem_braidSubarrangement_iff K).mpr ⟨i, j, hlt, hij, rfl⟩)
      simpa [hyperplane_mk, sub_eq_zero] using hm
    · rfl
    · have hm := h _ ((mem_braidSubarrangement_iff K).mpr
        ⟨j, i, hgt, Finpartition.mem_part_comm.mp hij, rfl⟩)
      have heq : x j = x i := by
        simpa [hyperplane_mk, sub_eq_zero] using hm
      exact heq.symm
  · obtain ⟨i, j, hij, hji, rfl⟩ := (mem_braidSubarrangement_iff K).mp hH
    simp [hyperplane_mk, h i j hji]

private lemma braidSubarrangement_mono {K : Type*} [Field K] {ℓ : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin ℓ))} (hPQ : P ≤ Q) :
    braidSubarrangement K P ⊆ braidSubarrangement K Q := fun _ hH ↦ by
  obtain ⟨i, j, hij, hji, rfl⟩ := (mem_braidSubarrangement_iff K).mp hH
  exact (mem_braidSubarrangement_iff K).mpr ⟨i, j, hij, Finpartition.part_mono hPQ i hji, rfl⟩

private lemma center_braidSubarrangement_mem_flatFinset {K : Type*} [Field K] {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ))) :
    center (braidSubarrangement K P) ∈ flatFinset (braidCentral K ℓ) :=
  mem_flatFinset_iff.mpr
    ⟨braidSubarrangement K P, braidSubarrangement_subset_braidCentral K P, rfl⟩

private lemma center_ofSetoid_braidFlatSetoid {K : Type*} [Field K] {ℓ : ℕ}
    (X : Flat (braidCentral K ℓ))
    [DecidableRel (braidFlatSetoid X).r] :
    center (braidSubarrangement K (Finpartition.ofSetoid (braidFlatSetoid X))) = X.subspace := by
  refine le_antisymm ?_ ?_
  · have hloc : localize (braidCentral K ℓ) X.subspace ⊆
        braidSubarrangement K (Finpartition.ofSetoid (braidFlatSetoid X)) := fun H hH ↦ by
      obtain ⟨hHA, hXH⟩ := mem_localize_iff.mp hH
      obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hHA
      refine (mem_braidSubarrangement_iff K).mpr ⟨i, j, hij, ?_, rfl⟩
      rw [Finpartition.mem_part_ofSetoid_iff_rel, braidFlatSetoid_rel]
      intro x hx
      simpa [hyperplane_mk, sub_eq_zero] using hXH hx
    exact (center_mono hloc).trans_eq (center_localize_flat X)
  · intro x hx
    refine (mem_center_braidSubarrangement_iff K).mpr fun i j hij ↦ ?_
    rw [Finpartition.mem_part_ofSetoid_iff_rel, braidFlatSetoid_rel] at hij
    exact hij x hx

/-- Canonical order isomorphism between the flat lattice `Flat (braidCentral K ℓ)` and the finite
partition lattice `Finpartition (Finset.univ : Finset (Fin ℓ))` over any field `K`. -/
noncomputable def braidFlatOrderIsoFinpartition (K : Type*) [Field K] (ℓ : ℕ) :
    Flat (braidCentral K ℓ) ≃o Finpartition (Finset.univ : Finset (Fin ℓ)) where
  toFun X := by classical exact Finpartition.ofSetoid (braidFlatSetoid X)
  invFun P :=
    ⟨OrderDual.toDual (center (braidSubarrangement K P)),
      center_braidSubarrangement_mem_flatFinset P⟩
  left_inv X := by
    classical
    exact Flat.ext (center_ofSetoid_braidFlatSetoid X)
  right_inv P := by
    classical
    refine Finpartition.ext_of_part fun i _ ↦ ?_
    ext j
    rw [Finpartition.mem_part_ofSetoid_iff_rel]
    change (∀ x ∈ center (braidSubarrangement K P), x i = x j) ↔ j ∈ P.part i
    refine ⟨fun h ↦ ?_, fun h x hx ↦ (mem_center_braidSubarrangement_iff K).mp hx i j h⟩
    let ind : Fin ℓ → K := fun k ↦ if k ∈ P.part i then (1 : K) else 0
    have hind : ind ∈ center (braidSubarrangement K P) := by
      rw [mem_center_braidSubarrangement_iff]
      intro a b hab
      dsimp only [ind]
      have heqv : a ∈ P.part i ↔ b ∈ P.part i :=
        have hpi : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
        ⟨fun ha ↦ P.part_eq_of_mem hpi ha ▸ hab,
          fun hb ↦ P.part_eq_of_mem hpi hb ▸ Finpartition.mem_part_comm.mp hab⟩
      simp [heqv]
    have hij := h ind hind
    dsimp only [ind] at hij
    have hi : i ∈ P.part i := P.mem_part (Finset.mem_univ i)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hij
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hij
    exact one_ne_zero hij
  map_rel_iff' {X Y} := by
    classical
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsub : center (braidSubarrangement K (Finpartition.ofSetoid (braidFlatSetoid Y))) ≤
          center (braidSubarrangement K (Finpartition.ofSetoid (braidFlatSetoid X))) :=
        center_mono (braidSubarrangement_mono h)
      rw [center_ofSetoid_braidFlatSetoid X, center_ofSetoid_braidFlatSetoid Y] at hsub
      exact Flat.le_iff.mpr hsub
    · refine Finpartition.le_iff_forall_part_subset.mpr fun a b hb ↦ ?_
      change b ∈ (Finpartition.ofSetoid (braidFlatSetoid X)).part a at hb
      change b ∈ (Finpartition.ofSetoid (braidFlatSetoid Y)).part a
      rw [Finpartition.mem_part_ofSetoid_iff_rel, braidFlatSetoid_rel] at hb ⊢
      exact fun x hx ↦ hb x (Flat.le_iff.mp h hx)

/-- Membership in a block of `braidFlatOrderIsoFinpartition K ℓ X`. -/
@[simp, grind =]
theorem mem_part_braidFlatOrderIsoFinpartition_iff {K : Type*} [Field K] {ℓ : ℕ}
    (X : Flat (braidCentral K ℓ)) {i j : Fin ℓ} :
    j ∈ (braidFlatOrderIsoFinpartition K ℓ X).part i ↔ ∀ x ∈ X.subspace, x i = x j := by
  classical
  change j ∈ (Finpartition.ofSetoid (braidFlatSetoid X)).part i ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel, braidFlatSetoid_rel]

/-- Forward characterization of `braidFlatOrderIsoFinpartition` via `Finpartition.ofSetoid`. -/
theorem braidFlatOrderIsoFinpartition_apply {K : Type*} [Field K] {ℓ : ℕ}
    (X : Flat (braidCentral K ℓ)) [DecidableRel (braidFlatSetoid X).r] :
    braidFlatOrderIsoFinpartition K ℓ X = Finpartition.ofSetoid (braidFlatSetoid X) := by
  refine Finpartition.ext_of_part fun i _ ↦ ?_
  ext j
  rw [mem_part_braidFlatOrderIsoFinpartition_iff, Finpartition.mem_part_ofSetoid_iff_rel,
    braidFlatSetoid_rel]

/-- Subspace of the inverse image `(braidFlatOrderIsoFinpartition K ℓ).symm P`. -/
@[simp, grind =]
theorem braidFlatOrderIsoFinpartition_symm_apply {K : Type*} [Field K] {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ))) :
    ((braidFlatOrderIsoFinpartition K ℓ).symm P).subspace = center (braidSubarrangement K P) := by
  rfl

/-- Under `braidFlatOrderIsoFinpartition`, the atom flat `Flat.ofHyperplane _ hH` corresponding
to `x i - x j = 0` (`i < j`) maps to `Finpartition.pairPartition univ i j`. -/
theorem braidFlatOrderIsoFinpartition_ofHyperplane {K : Type*} [Field K] {ℓ : ℕ}
    {i j : Fin ℓ} (hij : i < j)
    (hH : Projectivization.mk K (braidForm K i j) (braidForm_ne_zero K hij.ne) ∈
      braidCentral K ℓ) :
    braidFlatOrderIsoFinpartition K ℓ (Flat.ofHyperplane (braidCentral K ℓ) hH) =
      Finpartition.pairPartition Finset.univ i j (Finset.subset_univ _) := by
  apply (braidFlatOrderIsoFinpartition K ℓ).symm.injective
  rw [OrderIso.symm_apply_apply]
  apply Flat.ext
  rw [braidFlatOrderIsoFinpartition_symm_apply, Flat.subspace_ofHyperplane]
  ext x
  have hxH : x ∈ hyperplane (Projectivization.mk K (braidForm K i j)
      (braidForm_ne_zero K hij.ne)) ↔ x i = x j := by
    rw [hyperplane_mk, LinearMap.mem_ker, braidForm_apply, sub_eq_zero]
  rw [hxH, mem_center_braidSubarrangement_iff]
  refine ⟨fun heq a b hab ↦ ?_, fun h ↦ h i j ?_⟩
  · by_cases ha : a = i
    · subst ha
      rw [Finpartition.part_pairPartition] at hab
      rcases Finset.mem_insert.mp hab with rfl | hbj
      · rfl
      · rw [Finset.mem_singleton.mp hbj]; exact heq
    · by_cases haj : a = j
      · subst haj
        have hpj : (Finpartition.pairPartition Finset.univ i a
            (Finset.subset_univ _)).part a = {i, a} := by
          rw [Finpartition.part_eq_of_mem _ (Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))]
        rw [hpj] at hab
        rcases Finset.mem_insert.mp hab with rfl | hba
        · exact heq.symm
        · rw [Finset.mem_singleton.mp hba]
      · have hpart : (Finpartition.pairPartition Finset.univ i j
            (Finset.subset_univ _)).part a = {a} :=
          Finpartition.part_eq_of_mem _
            (Finpartition.mem_parts_pairPartition.mpr (Or.inr ⟨a, by simp [ha, haj], rfl⟩))
            (Finset.mem_singleton_self a)
        rw [hpart, Finset.mem_singleton] at hab
        rw [hab]
  · rw [Finpartition.part_pairPartition]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)

private noncomputable def centerBraidSubarrangementLinearEquiv (K : Type*) [Field K] {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ))) :
    ↥(center (braidSubarrangement K P)) ≃ₗ[K] (P.parts → K) where
  toFun x B := x.1 (P.partRep B.2)
  invFun f := ⟨fun i ↦ f ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩,
    (mem_center_braidSubarrangement_iff K).mpr fun i j hij ↦ by
      have hp : P.part i = P.part j :=
        (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ i)) hij).symm ▸ rfl
      exact congrArg f (Subtype.ext hp)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext <| funext fun i ↦ by
    have hmem : P.partRep (P.part_mem.mpr (Finset.mem_univ i)) ∈ P.part i :=
      P.partRep_mem (P.part_mem.mpr (Finset.mem_univ i))
    exact ((mem_center_braidSubarrangement_iff K).mp x.2 i _ hmem).symm
  right_inv f := funext fun B ↦ congrArg f (Subtype.ext (P.part_partRep B.2))

/-- For any partition `P`, the rank of `(braidFlatOrderIsoFinpartition K ℓ).symm P` plus `#P.parts`
equals `ℓ`. -/
theorem rank_symm_braidFlatOrderIsoFinpartition (K : Type*) [Field K] {ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin ℓ))) :
    ((braidFlatOrderIsoFinpartition K ℓ).symm P).rank + #P.parts = ℓ := by
  rw [Flat.rank_def, braidFlatOrderIsoFinpartition_symm_apply]
  have h1 : Module.finrank K (center (braidSubarrangement K P)) = #P.parts := by
    rw [(centerBraidSubarrangementLinearEquiv K P).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h2 := Submodule.finrank_quotient_add_finrank (center (braidSubarrangement K P))
  rw [Module.finrank_fin_fun, h1] at h2
  exact h2

/-- Rank-block identity for any braid flat `X`:
`X.rank + #(braidFlatOrderIsoFinpartition K ℓ X).parts = ℓ`. -/
theorem rank_braidFlat_add_card_parts {K : Type*} [Field K] {ℓ : ℕ}
    (X : Flat (braidCentral K ℓ)) :
    X.rank + #(braidFlatOrderIsoFinpartition K ℓ X).parts = ℓ := by
  have h := rank_symm_braidFlatOrderIsoFinpartition K (braidFlatOrderIsoFinpartition K ℓ X)
  rwa [OrderIso.symm_apply_apply] at h

/-- Rank of a braid flat `X` equals `ℓ - #(braidFlatOrderIsoFinpartition K ℓ X).parts`. -/
theorem rank_braidFlat_eq_card_sub {K : Type*} [Field K] {ℓ : ℕ}
    (X : Flat (braidCentral K ℓ)) :
    X.rank = ℓ - #(braidFlatOrderIsoFinpartition K ℓ X).parts := by
  have h := rank_braidFlat_add_card_parts X
  omega

end BraidFlats

end HyperplaneArrangement

namespace Finpartition

open Finset

section CoversAndMerge

variable {α : Type*} [DecidableEq α] {s : Finset α}

private lemma covBy_of_mergeParts_aux (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) : P ⋖ P.mergeParts hI hJ := by
  refine ⟨P.lt_mergeParts hI hJ hIJ, fun R hPR hRM ↦ ?_⟩
  have h1 := card_parts_lt_of_lt hPR
  have h2 := card_parts_lt_of_lt hRM
  have h3 := P.card_parts_mergeParts_add_one hI hJ hIJ
  omega

private lemma exists_mergeParts_of_covBy_aux {P Q : Finpartition s} (hPQ : P ⋖ Q) :
    ∃ (I : Finset α) (hI : I ∈ P.parts) (J : Finset α) (hJ : J ∈ P.parts),
      I ≠ J ∧ Q = P.mergeParts hI hJ := by
  have hlt := card_parts_lt_of_lt hPQ.lt
  have hsum : ∑ B ∈ Q.parts, (P.subpartCount B - 1) ≠ 0 := by
    rw [sum_subpartCount_sub_one_eq hPQ.le]
    omega
  obtain ⟨B, hBQ, hBne⟩ := exists_ne_zero_of_sum_ne_zero hsum
  have hgt : 1 < #(P.subparts B) := by
    rw [← subpartCount_def]
    omega
  obtain ⟨I, hIsub, J, hJsub, hIJ⟩ := one_lt_card.mp hgt
  obtain ⟨hIP, hIB⟩ := mem_subparts_iff.mp hIsub
  obtain ⟨hJP, hJB⟩ := mem_subparts_iff.mp hJsub
  have hltM := P.lt_mergeParts hIP hJP hIJ
  have hMQ : P.mergeParts hIP hJP ≤ Q := fun K hKM ↦ by
    rw [parts_mergeParts, mem_insert] at hKM
    exact hKM.elim (fun h ↦ ⟨B, hBQ, h ▸ union_subset hIB hJB⟩)
      (fun h ↦ hPQ.le (mem_of_mem_erase (mem_of_mem_erase h)))
  exact (hPQ.eq_or_eq hltM.le hMQ).elim (fun h ↦ absurd h.symm hltM.ne)
    fun h ↦ ⟨I, hIP, J, hJP, hIJ, h.symm⟩

private lemma ne_union_left {P : Finpartition s} {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) : I ≠ I ∪ J := by
  intro heq
  obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hJ
  have hyI : y ∈ I := by
    rw [heq]
    exact subset_union_right hy
  exact disjoint_left.mp (P.disjoint hI hJ hIJ) hyI hy

private lemma ne_union_right {P : Finpartition s} {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) : J ≠ I ∪ J := by
  rw [union_comm]
  exact ne_union_left hJ hI hIJ.symm

/-- The union `I ∪ J` of two distinct parts `I ≠ J` of `P` is not itself a part of `P`. -/
theorem union_notMem_parts (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) : I ∪ J ∉ P.parts := by
  intro hU
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hI
  have heq : I = I ∪ J := P.eq_of_mem_parts hI hU hx (subset_union_left hx)
  exact ne_union_left hI hJ hIJ heq

/-- Removing the parts of `P.mergeParts hI hJ` from `P.parts` yields `{I, J}`. -/
theorem parts_sdiff_parts_mergeParts (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    P.parts \ (P.mergeParts hI hJ).parts = {I, J} := by
  ext K
  rw [mem_sdiff, parts_mergeParts, mem_insert, mem_erase, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hKP, hnot⟩
    by_contra hK
    push Not at hK
    exact hnot (Or.inr ⟨hK.2, hK.1, hKP⟩)
  · rintro (rfl | rfl)
    · refine ⟨hI, fun h ↦ h.elim (ne_union_left hI hJ hIJ) fun h' ↦ h'.2.1 rfl⟩
    · refine ⟨hJ, fun h ↦ h.elim (ne_union_right hI hJ hIJ) fun h' ↦ h'.1 rfl⟩

/-- Removing the parts of `P` from `(P.mergeParts hI hJ).parts` yields `{I ∪ J}`. -/
theorem mergeParts_sdiff_parts (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    (P.mergeParts hI hJ).parts \ P.parts = {I ∪ J} := by
  ext K
  rw [mem_sdiff, parts_mergeParts, mem_insert, mem_erase, mem_erase, mem_singleton]
  constructor
  · rintro ⟨hK | ⟨_, _, hKP⟩, hKnot⟩
    · exact hK
    · exact absurd hKP hKnot
  · rintro rfl
    exact ⟨Or.inl rfl, union_notMem_parts P hI hJ hIJ⟩

/-- If `P ⋖ Q` on a linearly ordered ambient type `α`, there is a unique ordered pair `(I, J)` of
blocks of `P` with `P.blockMin ⟨I, hI⟩ < P.blockMin ⟨J, hJ⟩` such that `Q = P.mergeParts hI hJ`. -/
theorem exists_unique_mergeParts_of_covBy {β : Type*} [LinearOrder β] {t : Finset β}
    {P Q : Finpartition t} (hPQ : P ⋖ Q) :
    ∃! p : Finset β × Finset β, ∃ (hI : p.1 ∈ P.parts) (hJ : p.2 ∈ P.parts),
      P.blockMin ⟨p.1, hI⟩ < P.blockMin ⟨p.2, hJ⟩ ∧ Q = P.mergeParts hI hJ := by
  obtain ⟨I, hI, J, hJ, hIJ, rfl⟩ := exists_mergeParts_of_covBy_aux hPQ
  have hne : P.blockMin ⟨I, hI⟩ ≠ P.blockMin ⟨J, hJ⟩ :=
    fun h ↦ hIJ (Subtype.ext_iff.mp (P.blockMin_injective h))
  obtain ⟨p, hp1, hp2, hlt, hpQ⟩ : ∃ p : Finset β × Finset β, ∃ (h1 : p.1 ∈ P.parts)
      (h2 : p.2 ∈ P.parts), P.blockMin ⟨p.1, h1⟩ < P.blockMin ⟨p.2, h2⟩ ∧
      P.mergeParts hI hJ = P.mergeParts h1 h2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(I, J), hI, hJ, hlt, rfl⟩
    · exact ⟨(J, I), hJ, hI, hgt, mergeParts_comm P hI hJ⟩
  refine ⟨p, ⟨hp1, hp2, hlt, hpQ⟩, ?_⟩
  rintro ⟨I', J'⟩ ⟨hI', hJ', hlt', hQ'⟩
  have hIJ' : I' ≠ J' := fun h ↦ hlt'.ne (congrArg P.blockMin (Subtype.ext h))
  have hp12 : p.1 ≠ p.2 := fun h ↦ hlt.ne (congrArg P.blockMin (Subtype.ext h))
  have hsdiff : ({p.1, p.2} : Finset (Finset β)) = {I', J'} := by
    rw [← parts_sdiff_parts_mergeParts P hp1 hp2 hp12, ← hpQ, hQ',
      parts_sdiff_parts_mergeParts P hI' hJ' hIJ']
  have hmem1 : p.1 ∈ ({I', J'} : Finset (Finset β)) := hsdiff ▸ mem_insert_self p.1 {p.2}
  have hmem2 : p.2 ∈ ({I', J'} : Finset (Finset β)) :=
    hsdiff ▸ mem_insert_of_mem (mem_singleton_self p.2)
  rcases mem_insert.mp hmem1 with h1I | h1J <;> rcases mem_insert.mp hmem2 with h2I | h2J
  · exact absurd (h1I.trans h2I.symm) hp12
  · rw [mem_singleton] at h2J; exact Prod.ext h1I.symm h2J.symm
  · rw [mem_singleton] at h1J
    exfalso; have h1 : I' = p.2 := h2I.symm; have h2 : J' = p.1 := h1J.symm
    subst h1 h2; exact lt_asymm hlt hlt'
  · rw [mem_singleton] at h1J h2J; exact absurd (h1J.trans h2J.symm) hp12

end CoversAndMerge

section BlockMinAndBjornerLabel

variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- Coarsening is antitone on `blockMinSet`: if `P ≤ Q`, then `Q.blockMinSet ⊆ P.blockMinSet`. -/
theorem blockMinSet_anti {P Q : Finpartition s} (hPQ : P ≤ Q) :
    Q.blockMinSet ⊆ P.blockMinSet := by
  intro x hx
  obtain ⟨C, rfl⟩ := mem_blockMinSet_iff.mp hx
  have hxs : Q.blockMin C ∈ s := Q.le C.2 (Q.blockMin_mem C)
  let B : Finset α := P.part (Q.blockMin C)
  have hBP : B ∈ P.parts := P.part_mem.mpr hxs
  have hBx : Q.blockMin C ∈ B := P.mem_part hxs
  obtain ⟨C', hC', hBC'⟩ := hPQ hBP
  have hBC : B ⊆ C.1 := (Q.eq_of_mem_parts hC' C.2 (hBC' hBx) (Q.blockMin_mem C)) ▸ hBC'
  exact mem_blockMinSet_iff.mpr ⟨⟨B, hBP⟩, le_antisymm (P.blockMin_le ⟨B, hBP⟩ hBx)
    (Q.blockMin_le C (hBC (P.blockMin_mem ⟨B, hBP⟩)))⟩

/-- For any strict coarsening `P < Q`, `P.blockMinSet \ Q.blockMinSet` is nonempty. -/
theorem blockMinSet_sdiff_nonempty_of_lt {P Q : Finpartition s} (hPQ : P < Q) :
    (P.blockMinSet \ Q.blockMinSet).Nonempty := by
  rw [← Finset.card_pos, card_sdiff_of_subset (blockMinSet_anti hPQ.le),
    card_blockMinSet, card_blockMinSet]
  have := card_parts_lt_of_lt hPQ; omega

/-- For `P ≤ Q`, the cardinality of `P.blockMinSet \ Q.blockMinSet` equals `#P.parts - #Q.parts`. -/
theorem card_blockMinSet_sdiff_eq_of_le {P Q : Finpartition s} (hPQ : P ≤ Q) :
    #(P.blockMinSet \ Q.blockMinSet) = #P.parts - #Q.parts := by
  rw [card_sdiff_of_subset (blockMinSet_anti hPQ), card_blockMinSet, card_blockMinSet]

private lemma blockMin_mergeParts_union {P : Finpartition s} {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) :
    (P.mergeParts hI hJ).blockMin ⟨I ∪ J, by rw [parts_mergeParts]; exact mem_insert_self _ _⟩ =
      min (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) := by
  refine le_antisymm ?_ ?_
  · rcases min_cases (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
      [rw [hmin]; rw [hmin]] <;> exact (P.mergeParts hI hJ).blockMin_le _
        (by first | exact subset_union_left (P.blockMin_mem _)
                  | exact subset_union_right (P.blockMin_mem _))
  · rcases mem_union.mp ((P.mergeParts hI hJ).blockMin_mem
        ⟨I ∪ J, by rw [parts_mergeParts]; exact mem_insert_self _ _⟩) with hmI | hmJ
    · exact (min_le_left _ _).trans (P.blockMin_le ⟨I, hI⟩ hmI)
    · exact (min_le_right _ _).trans (P.blockMin_le ⟨J, hJ⟩ hmJ)

/-- Merging two distinct blocks `I ≠ J` removes `max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)`
from `P.blockMinSet`. -/
theorem blockMinSet_mergeParts (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    (P.mergeParts hI hJ).blockMinSet =
      P.blockMinSet.erase (max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)) := by
  have hsub : (P.mergeParts hI hJ).blockMinSet ⊆
      P.blockMinSet.erase (max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)) := by
    intro x hx; obtain ⟨B, rfl⟩ := mem_blockMinSet_iff.mp hx
    refine mem_erase.mpr
      ⟨?_, blockMinSet_anti (P.le_mergeParts hI hJ) (mem_blockMinSet_iff.mpr ⟨B, rfl⟩)⟩
    intro heq
    have hmem : max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) ∈ B.1 :=
      heq ▸ (P.mergeParts hI hJ).blockMin_mem B
    have hmemU : max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) ∈ I ∪ J := by
      rcases max_cases (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]; exact subset_union_left (P.blockMin_mem ⟨I, hI⟩)
      · rw [hmax]; exact subset_union_right (P.blockMin_mem ⟨J, hJ⟩)
    have hBU : B.1 = I ∪ J := (P.mergeParts hI hJ).eq_of_mem_parts B.2
      (by rw [parts_mergeParts]; exact mem_insert_self _ _) hmem hmemU
    have hmin_eq : (P.mergeParts hI hJ).blockMin B =
        min (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) :=
      (congrArg (P.mergeParts hI hJ).blockMin (Subtype.ext hBU)).trans
        (blockMin_mergeParts_union hI hJ)
    rw [heq] at hmin_eq
    have hne : P.blockMin ⟨I, hI⟩ ≠ P.blockMin ⟨J, hJ⟩ :=
      fun h ↦ hIJ (Subtype.ext_iff.mp (P.blockMin_injective h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le] at hmin_eq; exact hlt.ne' hmin_eq
    · rw [max_eq_left hgt.le, min_eq_right hgt.le] at hmin_eq; exact hgt.ne hmin_eq.symm
  refine eq_of_subset_of_card_le hsub ?_
  have hmax_mem : max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) ∈ P.blockMinSet := by
    rcases max_cases (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
      rw [hmax] <;> exact mem_blockMinSet_iff.mpr ⟨⟨_, ‹_›⟩, rfl⟩
  rw [card_erase_of_mem hmax_mem, card_blockMinSet, card_blockMinSet]
  have hc := P.card_parts_mergeParts_add_one hI hJ hIJ; omega

/-- Merging two distinct blocks `I ≠ J` yields `P.blockMinSet \ (P.mergeParts hI hJ).blockMinSet`
equal to `{max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)}`. -/
theorem blockMinSet_sdiff_mergeParts (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    P.blockMinSet \ (P.mergeParts hI hJ).blockMinSet =
      {max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)} := by
  rw [blockMinSet_mergeParts P hI hJ hIJ]
  have hmax_mem : max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) ∈ P.blockMinSet := by
    rcases max_cases (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax]; exact mem_blockMinSet_iff.mpr ⟨⟨I, hI⟩, rfl⟩
    · rw [hmax]; exact mem_blockMinSet_iff.mpr ⟨⟨J, hJ⟩, rfl⟩
  ext x
  simp only [mem_sdiff, mem_erase, mem_singleton, not_and]
  refine ⟨fun ⟨hx, hn⟩ ↦ ?_, by rintro rfl; exact ⟨hmax_mem, fun h _ ↦ absurd rfl h⟩⟩
  by_contra hne
  exact hn hne hx

/-- Björner's $R$-labeling on covering pairs of `Finpartition s` (`s : Finset α`,
`[LinearOrder α]`): assigns `some a` where `a` is the unique element of
`P.blockMinSet \ Q.blockMinSet` whenever `P ⋖ Q`, and `none` otherwise. -/
noncomputable def bjornerLabel (P Q : Finpartition s) : Option α := by
  classical
  exact if h : P ⋖ Q then
    some ((P.blockMinSet \ Q.blockMinSet).min' (blockMinSet_sdiff_nonempty_of_lt h.lt))
  else none

/-- Definitional formula for `bjornerLabel` on a covering pair `P ⋖ Q`. -/
theorem bjornerLabel_of_covBy {P Q : Finpartition s} (hPQ : P ⋖ Q) :
    bjornerLabel P Q =
      some ((P.blockMinSet \ Q.blockMinSet).min' (blockMinSet_sdiff_nonempty_of_lt hPQ.lt)) := by
  classical simp [bjornerLabel, hPQ]

/-- `bjornerLabel P Q = none` if and only if `¬ P ⋖ Q`. -/
@[simp, grind =]
theorem bjornerLabel_eq_none_iff {P Q : Finpartition s} :
    bjornerLabel P Q = none ↔ ¬ P ⋖ Q := by
  classical simp [bjornerLabel]

/-- Definitional characterization of `bjornerLabel`. -/
theorem bjornerLabel_def {P Q : Finpartition s} [Decidable (P ⋖ Q)] :
    bjornerLabel P Q =
      if h : P ⋖ Q then
        some ((P.blockMinSet \ Q.blockMinSet).min' (blockMinSet_sdiff_nonempty_of_lt h.lt))
      else none := by
  by_cases h : P ⋖ Q
  · simp [bjornerLabel_of_covBy h, h]
  · simp [bjornerLabel_eq_none_iff.mpr h, h]

/-- `bjornerLabel P Q = some a` if and only if `P ⋖ Q` and `P.blockMinSet \ Q.blockMinSet = {a}`. -/
theorem bjornerLabel_eq_some_iff {P Q : Finpartition s} {a : α} :
    bjornerLabel P Q = some a ↔ P ⋖ Q ∧ P.blockMinSet \ Q.blockMinSet = {a} := by
  constructor
  · intro h
    have hcov : P ⋖ Q := by
      by_contra hnot
      rw [bjornerLabel_eq_none_iff.mpr hnot] at h
      cases h
    rw [bjornerLabel_of_covBy hcov, Option.some.injEq] at h
    obtain ⟨I, hI, J, hJ, hIJ, rfl⟩ := exists_mergeParts_of_covBy_aux hcov
    have hset : P.blockMinSet \ (P.mergeParts hI hJ).blockMinSet =
        {max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)} :=
      blockMinSet_sdiff_mergeParts P hI hJ hIJ
    have hm := min'_mem _ (blockMinSet_sdiff_nonempty_of_lt hcov.lt)
    rw [h, hset, mem_singleton] at hm
    exact ⟨hcov, by rw [hset, hm]⟩
  · rintro ⟨hcov, hsdiff⟩
    rw [bjornerLabel_of_covBy hcov, Option.some.injEq]
    have hm : (P.blockMinSet \ Q.blockMinSet).min'
        (blockMinSet_sdiff_nonempty_of_lt hcov.lt) ∈ ({a} : Finset α) := by
      rw [← hsdiff]
      exact min'_mem _ _
    exact mem_singleton.mp hm

/-- On a two-block merge `P.mergeParts hI hJ` (`I ≠ J`), `bjornerLabel` evaluates to
`some (max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩))`. -/
@[simp]
theorem bjornerLabel_mergeParts (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    bjornerLabel P (P.mergeParts hI hJ) =
      some (max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)) :=
  bjornerLabel_eq_some_iff.mpr
    ⟨covBy_of_mergeParts_aux P hI hJ hIJ, blockMinSet_sdiff_mergeParts P hI hJ hIJ⟩

/-- Integer-valued Björner $R$-labeling on `Finpartition s` for `s : Finset (Fin ℓ)`: returns
`(a.1 : ℤ) + 1` when `bjornerLabel P Q = some a` (in particular `≥ 2` on every cover), and `0`
otherwise. -/
noncomputable def bjornerLabelNat {ℓ : ℕ} {s : Finset (Fin ℓ)}
    (P Q : Finpartition s) : ℤ :=
  match bjornerLabel P Q with
  | some a => (a.1 : ℤ) + 1
  | none => 0

/-- Definitional formula for `bjornerLabelNat`. -/
theorem bjornerLabelNat_def {ℓ : ℕ} {s : Finset (Fin ℓ)} (P Q : Finpartition s) :
    bjornerLabelNat P Q =
      match bjornerLabel P Q with
      | some a => (a.1 : ℤ) + 1
      | none => 0 := by rfl

/-- When `bjornerLabel P Q = some a`, `bjornerLabelNat P Q = (a.1 : ℤ) + 1`. -/
theorem bjornerLabelNat_eq_of_bjornerLabel_eq_some {ℓ : ℕ} {s : Finset (Fin ℓ)}
    {P Q : Finpartition s} {a : Fin ℓ} (h : bjornerLabel P Q = some a) :
    bjornerLabelNat P Q = (a.1 : ℤ) + 1 := by
  rw [bjornerLabelNat_def, h]

/-- Evaluation of `bjornerLabelNat` on a two-block merge `P.mergeParts hI hJ`. -/
theorem bjornerLabelNat_mergeParts {ℓ : ℕ} {s : Finset (Fin ℓ)} (P : Finpartition s)
    {I J : Finset (Fin ℓ)} (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J) :
    bjornerLabelNat P (P.mergeParts hI hJ) =
      ((max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)).1 : ℤ) + 1 :=
  bjornerLabelNat_eq_of_bjornerLabel_eq_some (bjornerLabel_mergeParts P hI hJ hIJ)

/-- On every covering pair `P ⋖ Q`, `bjornerLabelNat P Q ≥ 2`. -/
theorem two_le_bjornerLabelNat_of_covBy {ℓ : ℕ} {s : Finset (Fin ℓ)}
    {P Q : Finpartition s} (hPQ : P ⋖ Q) : 2 ≤ bjornerLabelNat P Q := by
  obtain ⟨a, ha⟩ : ∃ a, bjornerLabel P Q = some a :=
    ⟨_, bjornerLabel_of_covBy hPQ⟩
  rw [bjornerLabelNat_eq_of_bjornerLabel_eq_some ha]
  obtain ⟨-, hsdiff⟩ := bjornerLabel_eq_some_iff.mp ha
  have ha_mem : a ∈ P.blockMinSet \ Q.blockMinSet := hsdiff ▸ mem_singleton_self a
  have haP : a ∈ P.blockMinSet := (mem_sdiff.mp ha_mem).1
  have ha_notQ : a ∉ Q.blockMinSet := (mem_sdiff.mp ha_mem).2
  have has : a ∈ s := P.blockMinSet_subset haP
  have hs : s.Nonempty := ⟨a, has⟩
  have hminQ : s.min' hs ∈ Q.blockMinSet :=
    mem_blockMinSet_iff.mpr ⟨_, Q.blockEnumEquiv_zero_min' hs⟩
  have hne : s.min' hs ≠ a := fun h ↦ ha_notQ (h ▸ hminQ)
  have hlt : s.min' hs < a := lt_of_le_of_ne (min'_le s a has) hne
  have h1 : 1 ≤ a.1 := Nat.lt_of_le_of_lt (Nat.zero_le (s.min' hs).1) hlt
  omega

/-- On every covering pair `P ⋖ Q`, `0 < bjornerLabelNat P Q`. -/
theorem bjornerLabelNat_pos_of_covBy {ℓ : ℕ} {s : Finset (Fin ℓ)}
    {P Q : Finpartition s} (hPQ : P ⋖ Q) : 0 < bjornerLabelNat P Q := by
  have := two_le_bjornerLabelNat_of_covBy hPQ
  omega

end BlockMinAndBjornerLabel

section MaximalChains

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Predicate that a list `c : List (Finpartition s)` is a maximal (saturated covering) chain from
`P` to `Q` in `Finpartition s`. -/
def IsMaximalChainIcc (P Q : Finpartition s) (c : List (Finpartition s)) : Prop :=
  c.head? = some P ∧ c.getLast? = some Q ∧ c.IsChain (· ⋖ ·)

/-- Definitional characterization of `IsMaximalChainIcc`. -/
theorem isMaximalChainIcc_def (P Q : Finpartition s) (c : List (Finpartition s)) :
    IsMaximalChainIcc P Q c ↔ c.head? = some P ∧ c.getLast? = some Q ∧ c.IsChain (· ⋖ ·) :=
  Iff.rfl

private lemma isMaximalChainIcc_singleton (P : Finpartition s) : IsMaximalChainIcc P P [P] :=
  ⟨rfl, rfl, List.isChain_singleton P⟩

private lemma isMaximalChainIcc_cons_cons {P R Q : Finpartition s} {c : List (Finpartition s)} :
    IsMaximalChainIcc P Q (P :: R :: c) ↔ P ⋖ R ∧ IsMaximalChainIcc R Q (R :: c) := by
  simp only [IsMaximalChainIcc, List.head?_cons, List.getLast?_cons_cons,
    List.isChain_cons_cons, true_and]
  exact ⟨fun ⟨hgl, hcov, hch⟩ ↦ ⟨hcov, hgl, hch⟩,
    fun ⟨hcov, hgl, hch⟩ ↦ ⟨hgl, hcov, hch⟩⟩

private lemma le_of_isMaximalChainIcc {P Q : Finpartition s} {c : List (Finpartition s)}
    (hc : IsMaximalChainIcc P Q c) : P ≤ Q := by
  induction c generalizing P with
  | nil => simp [IsMaximalChainIcc] at hc
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [IsMaximalChainIcc, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at hc
      rw [← hc.1, ← hc.2.1]
    | cons y ys =>
      simp only [IsMaximalChainIcc, List.head?_cons, Option.some.injEq] at hc
      obtain ⟨rfl, hgl, hch⟩ := hc
      obtain ⟨hcov, hch'⟩ := List.isChain_cons_cons.mp hch
      exact hcov.le.trans (ih ⟨rfl, by simpa using hgl, hch'⟩)

/-- Every maximal chain from `P` to `Q` in `Finpartition s` has length `#P.parts - #Q.parts + 1`. -/
theorem length_of_isMaximalChainIcc {P Q : Finpartition s} {c : List (Finpartition s)}
    (hc : IsMaximalChainIcc P Q c) : c.length = #P.parts - #Q.parts + 1 := by
  induction c generalizing P with
  | nil => simp [IsMaximalChainIcc] at hc
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [IsMaximalChainIcc, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at hc
      rw [← hc.1, ← hc.2.1, Nat.sub_self, List.length_singleton]
    | cons y ys =>
      have hx : P = x := (Option.some.inj hc.1).symm
      subst hx
      obtain ⟨hcov, hc'⟩ := isMaximalChainIcc_cons_cons.mp hc
      obtain ⟨I, hI, J, hJ, hIJ, rfl⟩ := exists_mergeParts_of_covBy_aux hcov
      have hcard := P.card_parts_mergeParts_add_one hI hJ hIJ
      have hsub : #Q.parts ≤ #(P.mergeParts hI hJ).parts := by
        rcases eq_or_lt_of_le (le_of_isMaximalChainIcc hc') with rfl | hlt
        · exact le_rfl
        · exact (card_parts_lt_of_lt hlt).le
      rw [List.length_cons, ih hc']
      omega

section ChainLabels

variable {β : Type*} [LinearOrder β] {t : Finset β}

/-- The list of Björner labels along a chain `c : List (Finpartition t)`. -/
noncomputable def chainLabels : List (Finpartition t) → List β
  | [] => []
  | [_] => []
  | P :: Q :: rest =>
    match bjornerLabel P Q with
    | some a => a :: chainLabels (Q :: rest)
    | none => chainLabels (Q :: rest)

@[simp]
theorem chainLabels_nil : chainLabels ([] : List (Finpartition t)) = [] := by rfl

@[simp]
theorem chainLabels_singleton (P : Finpartition t) : chainLabels [P] = [] := by rfl

/-- Definitional recursion step for `chainLabels`. -/
theorem chainLabels_cons_cons (P Q : Finpartition t) (rest : List (Finpartition t)) :
    chainLabels (P :: Q :: rest) =
      match bjornerLabel P Q with
      | some a => a :: chainLabels (Q :: rest)
      | none => chainLabels (Q :: rest) := by rfl

/-- Along a covering step `P ⋖ Q`, `chainLabels` prepends the unique element of
`P.blockMinSet \ Q.blockMinSet`. -/
theorem chainLabels_cons_cons_of_covBy {P Q : Finpartition t} (rest : List (Finpartition t))
    (hPQ : P ⋖ Q) :
    chainLabels (P :: Q :: rest) =
      (P.blockMinSet \ Q.blockMinSet).min' (blockMinSet_sdiff_nonempty_of_lt hPQ.lt) ::
        chainLabels (Q :: rest) := by
  rw [chainLabels_cons_cons, bjornerLabel_of_covBy hPQ]

/-- The list of integer Björner labels `bjornerLabelNat` along a chain `c`. -/
noncomputable def chainLabelsNat {ℓ : ℕ} {u : Finset (Fin ℓ)} :
    List (Finpartition u) → List ℤ
  | [] => []
  | [_] => []
  | P :: Q :: rest => bjornerLabelNat P Q :: chainLabelsNat (Q :: rest)

@[simp]
theorem chainLabelsNat_nil {ℓ : ℕ} {u : Finset (Fin ℓ)} :
    chainLabelsNat ([] : List (Finpartition u)) = [] := by rfl

@[simp]
theorem chainLabelsNat_singleton {ℓ : ℕ} {u : Finset (Fin ℓ)} (P : Finpartition u) :
    chainLabelsNat [P] = [] := by rfl

/-- Definitional recursion step for `chainLabelsNat`. -/
theorem chainLabelsNat_cons_cons {ℓ : ℕ} {u : Finset (Fin ℓ)} (P Q : Finpartition u)
    (rest : List (Finpartition u)) :
    chainLabelsNat (P :: Q :: rest) =
      bjornerLabelNat P Q :: chainLabelsNat (Q :: rest) := by rfl

/-- On any maximal chain `c` from `P` to `Q`, the multiset (list) of Björner labels has finset
equal to `P.blockMinSet \ Q.blockMinSet`. -/
theorem chainLabels_toFinset_of_isMaximalChainIcc {P Q : Finpartition t}
    {c : List (Finpartition t)} (hc : IsMaximalChainIcc P Q c) :
    (chainLabels c).toFinset = P.blockMinSet \ Q.blockMinSet := by
  induction c generalizing P with
  | nil => simp [IsMaximalChainIcc] at hc
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [IsMaximalChainIcc, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at hc
      rw [← hc.1, ← hc.2.1, chainLabels_singleton, List.toFinset_nil, sdiff_self]
      rfl
    | cons y ys =>
      have hx : P = x := (Option.some.inj hc.1).symm
      subst hx
      obtain ⟨hcov, hc'⟩ := isMaximalChainIcc_cons_cons.mp hc
      rw [chainLabels_cons_cons_of_covBy ys hcov, List.toFinset_cons, ih hc']
      obtain ⟨a, ha⟩ : ∃ a, bjornerLabel P y = some a := ⟨_, bjornerLabel_of_covBy hcov⟩
      have ha_eq : (P.blockMinSet \ y.blockMinSet).min'
          (blockMinSet_sdiff_nonempty_of_lt hcov.lt) = a :=
        Option.some.inj ((bjornerLabel_of_covBy hcov).symm.trans ha)
      obtain ⟨-, hsdiff⟩ := bjornerLabel_eq_some_iff.mp ha
      rw [ha_eq]
      have hsub1 : y.blockMinSet ⊆ P.blockMinSet := blockMinSet_anti hcov.le
      have hsub2 : Q.blockMinSet ⊆ y.blockMinSet := blockMinSet_anti (le_of_isMaximalChainIcc hc')
      ext z
      simp only [mem_insert, mem_sdiff]
      constructor
      · rintro (rfl | ⟨hzy, hzQ⟩)
        · have hzmem : z ∈ P.blockMinSet \ y.blockMinSet := hsdiff ▸ mem_singleton_self z
          exact ⟨(mem_sdiff.mp hzmem).1, fun hzQ ↦ (mem_sdiff.mp hzmem).2 (hsub2 hzQ)⟩
        · exact ⟨hsub1 hzy, hzQ⟩
      · rintro ⟨hzP, hzQ⟩
        by_cases hzy : z ∈ y.blockMinSet
        · exact Or.inr ⟨hzy, hzQ⟩
        · have hzmem : z ∈ P.blockMinSet \ y.blockMinSet := mem_sdiff.mpr ⟨hzP, hzy⟩
          rw [hsdiff, mem_singleton] at hzmem
          exact Or.inl hzmem

/-- On any maximal chain `c` from `P` to `Q`, all Björner labels in `chainLabels c` are pairwise
distinct (`Nodup`). -/
theorem chainLabels_nodup_of_isMaximalChainIcc {P Q : Finpartition t}
    {c : List (Finpartition t)} (hc : IsMaximalChainIcc P Q c) :
    (chainLabels c).Nodup := by
  induction c generalizing P with
  | nil => simp [IsMaximalChainIcc] at hc
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hx : P = x := (Option.some.inj hc.1).symm
      subst hx
      obtain ⟨hcov, hc'⟩ := isMaximalChainIcc_cons_cons.mp hc
      rw [chainLabels_cons_cons_of_covBy ys hcov, List.nodup_cons]
      refine ⟨?_, ih hc'⟩
      intro hmem
      have hfin := List.mem_toFinset.mpr hmem
      rw [chainLabels_toFinset_of_isMaximalChainIcc hc'] at hfin
      have hmin_mem : (P.blockMinSet \ y.blockMinSet).min'
          (blockMinSet_sdiff_nonempty_of_lt hcov.lt) ∈ P.blockMinSet \ y.blockMinSet :=
        min'_mem _ _
      exact (mem_sdiff.mp hmin_mem).2 (mem_sdiff.mp hfin).1

private lemma length_chainLabels_of_isChain {c : List (Finpartition t)}
    (hc : c.IsChain (· ⋖ ·)) : (chainLabels c).length = c.length - 1 := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨hcov, hch⟩ := List.isChain_cons_cons.mp hc
      rw [chainLabels_cons_cons_of_covBy ys hcov, List.length_cons, ih hch]
      simp

private lemma chainLabelsNat_eq_map_of_isChain {ℓ : ℕ} {u : Finset (Fin ℓ)}
    {c : List (Finpartition u)} (hc : c.IsChain (· ⋖ ·)) :
    chainLabelsNat c = (chainLabels c).map fun a : Fin ℓ ↦ (a.1 : ℤ) + 1 := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨hcov, hch⟩ := List.isChain_cons_cons.mp hc
      rw [chainLabelsNat_cons_cons, chainLabels_cons_cons_of_covBy ys hcov, List.map_cons,
        ih hch, bjornerLabelNat_eq_of_bjornerLabel_eq_some (bjornerLabel_of_covBy hcov)]

/-- On any maximal chain `c` from `P` to `Q` in `Finpartition u` (`u : Finset (Fin ℓ)`), all
integer labels in `chainLabelsNat c` are pairwise distinct. -/
theorem chainLabelsNat_nodup_of_isMaximalChainIcc {ℓ : ℕ} {u : Finset (Fin ℓ)}
    {P Q : Finpartition u} {c : List (Finpartition u)} (hc : IsMaximalChainIcc P Q c) :
    (chainLabelsNat c).Nodup := by
  rw [chainLabelsNat_eq_map_of_isChain hc.2.2]
  refine (chainLabels_nodup_of_isMaximalChainIcc hc).map fun a b h ↦ ?_
  ext
  omega

/-- On any maximal chain `c` from `P` to `Q` in `Finpartition u` (`u : Finset (Fin ℓ)`), the
finset of integer labels is the image of `P.blockMinSet \ Q.blockMinSet` under `a ↦ a.1 + 1`. -/
theorem chainLabelsNat_toFinset_of_isMaximalChainIcc {ℓ : ℕ} {u : Finset (Fin ℓ)}
    {P Q : Finpartition u} {c : List (Finpartition u)} (hc : IsMaximalChainIcc P Q c) :
    (chainLabelsNat c).toFinset =
      (P.blockMinSet \ Q.blockMinSet).image (fun a : Fin ℓ ↦ (a.1 : ℤ) + 1) := by
  rw [chainLabelsNat_eq_map_of_isChain hc.2.2, ← chainLabels_toFinset_of_isMaximalChainIcc hc]
  ext z
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

/-- On any maximal chain `c` from `⊥` to `⊤` in `Finpartition (Finset.univ : Finset (Fin ℓ))`,
the set of integer Björner labels is `Finset.Icc 2 (ℓ : ℤ)`. -/
theorem image_chainLabelsNat_bot_top {ℓ : ℕ}
    {c : List (Finpartition (Finset.univ : Finset (Fin ℓ)))}
    (hc : IsMaximalChainIcc (⊥ : Finpartition (Finset.univ : Finset (Fin ℓ))) ⊤ c) :
    (chainLabelsNat c).toFinset = Finset.Icc 2 (ℓ : ℤ) := by
  rw [chainLabelsNat_toFinset_of_isMaximalChainIcc hc]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · ext z
    simp only [mem_image, mem_sdiff, Finset.mem_Icc]
    refine ⟨fun ⟨a, _⟩ ↦ Fin.elim0 a, fun ⟨h2, h0⟩ ↦ by omega⟩
  · let z₀ : Fin ℓ := ⟨0, hpos⟩
    have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin ℓ))).blockMinSet = Finset.univ := by
      ext a
      simp only [mem_blockMinSet_iff, mem_univ, iff_true]
      refine ⟨⟨{a}, mem_bot_iff.mpr ⟨a, mem_univ a, rfl⟩⟩, ?_⟩
      simp [blockMin_def]
    have htop : (⊤ : Finpartition (Finset.univ : Finset (Fin ℓ))).blockMinSet = {z₀} := by
      have hne : (Finset.univ : Finset (Fin ℓ)) ≠ ∅ :=
        Finset.Nonempty.ne_empty ⟨z₀, mem_univ z₀⟩
      ext a
      simp only [mem_blockMinSet_iff, mem_singleton]
      constructor
      · rintro ⟨B, rfl⟩
        have hBu : B.1 = Finset.univ := mem_singleton.mp (parts_top hne ▸ B.2)
        exact le_antisymm (blockMin_le _ B (by rw [hBu]; exact mem_univ z₀))
          (Fin.le_def.mpr (Nat.zero_le _))
      · rintro rfl
        refine ⟨⟨Finset.univ, by rw [parts_top hne]; exact mem_singleton_self _⟩, ?_⟩
        exact le_antisymm (blockMin_le _ _ (mem_univ z₀)) (Fin.le_def.mpr (Nat.zero_le _))
    rw [hbot, htop]; ext z
    simp only [mem_image, mem_sdiff, mem_univ, mem_singleton, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha0, rfl⟩
      have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero fun h ↦ ha0 (Fin.ext h)
      have haℓ : a.1 < ℓ := a.2
      omega
    · rintro ⟨hz2, hzℓ⟩
      have hnonneg : 0 ≤ z - 1 := by omega
      have hto : ((z - 1).toNat : ℤ) = z - 1 := Int.toNat_of_nonneg hnonneg
      have hk : (z - 1).toNat < ℓ := by omega
      refine ⟨⟨(z - 1).toNat, hk⟩, fun h0 ↦ ?_, ?_⟩
      · have hval : (z - 1).toNat = 0 := by simpa [z₀] using congrArg Fin.val h0
        omega
      · change (((z - 1).toNat : ℤ) + 1 = z); omega

private lemma mem_blockMinSet_part_eq {P : Finpartition t} {a : β} (ha : a ∈ P.blockMinSet) :
    P.blockMin ⟨P.part a, P.part_mem.mpr (P.blockMinSet_subset ha)⟩ = a := by
  obtain ⟨B, rfl⟩ := mem_blockMinSet_iff.mp ha
  exact congrArg P.blockMin (Subtype.ext (P.part_blockMin B))

private lemma unique_first_step_rising {P Q : Finpartition t} (hPQ : P < Q) :
    let a₀ := (P.blockMinSet \ Q.blockMinSet).min' (blockMinSet_sdiff_nonempty_of_lt hPQ)
    let m₀ := (Q.part a₀).min' ⟨a₀, Q.mem_part (P.blockMinSet_subset
      (mem_sdiff.mp (min'_mem _ (blockMinSet_sdiff_nonempty_of_lt hPQ))).1)⟩
    ∃ (hI₀ : P.part m₀ ∈ P.parts) (hJ₀ : P.part a₀ ∈ P.parts),
      P.part m₀ ≠ P.part a₀ ∧ P.mergeParts hI₀ hJ₀ ≤ Q ∧
      bjornerLabel P (P.mergeParts hI₀ hJ₀) = some a₀ ∧
      ∀ C₁ : Finpartition t, P ⋖ C₁ → C₁ ≤ Q → bjornerLabel P C₁ = some a₀ →
        C₁ = P.mergeParts hI₀ hJ₀ := by
  intro a₀ m₀
  have ha₀_sdiff := min'_mem _ (blockMinSet_sdiff_nonempty_of_lt hPQ)
  obtain ⟨ha₀P, ha₀_notQ⟩ := mem_sdiff.mp ha₀_sdiff
  have ha₀t : a₀ ∈ t := P.blockMinSet_subset ha₀P
  have hB₀Q : Q.part a₀ ∈ Q.parts := Q.part_mem.mpr ha₀t
  have hm₀_mem : m₀ ∈ Q.part a₀ := min'_mem _ _
  have hm₀Q : m₀ ∈ Q.blockMinSet := mem_blockMinSet_iff.mpr ⟨⟨Q.part a₀, hB₀Q⟩, rfl⟩
  have hm₀P : m₀ ∈ P.blockMinSet := blockMinSet_anti hPQ.le hm₀Q
  have hm₀t : m₀ ∈ t := Q.le hB₀Q hm₀_mem
  have hm₀_lt_a₀ : m₀ < a₀ :=
    lt_of_le_of_ne (min'_le _ a₀ (Q.mem_part ha₀t))
      fun h ↦ ha₀_notQ (by change a₀ ∈ Q.blockMinSet; rwa [← h])
  have hI₀ : P.part m₀ ∈ P.parts := P.part_mem.mpr hm₀t
  have hJ₀ : P.part a₀ ∈ P.parts := P.part_mem.mpr ha₀t
  have hminI₀ : P.blockMin ⟨P.part m₀, hI₀⟩ = m₀ := mem_blockMinSet_part_eq hm₀P
  have hminJ₀ : P.blockMin ⟨P.part a₀, hJ₀⟩ = a₀ := mem_blockMinSet_part_eq ha₀P
  have hne : P.part m₀ ≠ P.part a₀ := fun heq ↦ by
    have : P.blockMin ⟨P.part m₀, hI₀⟩ = P.blockMin ⟨P.part a₀, hJ₀⟩ := by simp [heq]
    rw [hminI₀, hminJ₀] at this; exact hm₀_lt_a₀.ne this
  have hMQ : P.mergeParts hI₀ hJ₀ ≤ Q := by
    intro K hK; rw [parts_mergeParts, mem_insert] at hK
    rcases hK with rfl | hK
    · refine ⟨Q.part a₀, hB₀Q, union_subset ?_ ?_⟩
      · obtain ⟨C, hC, hsub⟩ := hPQ.le hI₀
        exact (Q.eq_of_mem_parts hC hB₀Q (hsub (P.mem_part hm₀t)) hm₀_mem) ▸ hsub
      · obtain ⟨C, hC, hsub⟩ := hPQ.le hJ₀
        exact (Q.eq_of_mem_parts hC hB₀Q (hsub (P.mem_part ha₀t)) (Q.mem_part ha₀t)) ▸ hsub
    · exact hPQ.le (mem_of_mem_erase (mem_of_mem_erase hK))
  have hlab : bjornerLabel P (P.mergeParts hI₀ hJ₀) = some a₀ := by
    rw [bjornerLabel_mergeParts P hI₀ hJ₀ hne, hminI₀, hminJ₀, max_eq_right hm₀_lt_a₀.le]
  refine ⟨hI₀, hJ₀, hne, hMQ, hlab, fun C₁ hPC₁ hC₁Q hlab₁ ↦ ?_⟩
  obtain ⟨I, hI, J, hJ, hIJ, rfl⟩ := exists_mergeParts_of_covBy_aux hPC₁
  have hneIJ : P.blockMin ⟨I, hI⟩ ≠ P.blockMin ⟨J, hJ⟩ :=
    fun h ↦ hIJ (Subtype.ext_iff.mp (P.blockMin_injective h))
  obtain ⟨I₁, h1, J₁, h2, hlt12, heqC⟩ : ∃ (I₁ : Finset β) (h1 : I₁ ∈ P.parts) (J₁ : Finset β)
      (h2 : J₁ ∈ P.parts), P.blockMin ⟨I₁, h1⟩ < P.blockMin ⟨J₁, h2⟩ ∧
      P.mergeParts hI hJ = P.mergeParts h1 h2 := by
    rcases lt_or_gt_of_ne hneIJ with hlt | hgt
    · exact ⟨I, hI, J, hJ, hlt, rfl⟩
    · exact ⟨J, hJ, I, hI, hgt, mergeParts_comm P hI hJ⟩
  have h12ne : I₁ ≠ J₁ := fun h ↦ hlt12.ne (congrArg P.blockMin (Subtype.ext h))
  rw [heqC] at hC₁Q hlab₁ ⊢
  rw [bjornerLabel_mergeParts P h1 h2 h12ne, max_eq_right hlt12.le, Option.some.injEq] at hlab₁
  have hJ_eq : J₁ = P.part a₀ := by rw [← hlab₁, P.part_blockMin]
  have h12_mem : P.blockMin ⟨I₁, h1⟩ ∈ Q.part a₀ := by
    obtain ⟨C, hC, hsub⟩ := hC₁Q (by rw [parts_mergeParts]; exact mem_insert_self _ _ :
      I₁ ∪ J₁ ∈ (P.mergeParts h1 h2).parts)
    have haU : a₀ ∈ I₁ ∪ J₁ := subset_union_right (hlab₁ ▸ P.blockMin_mem ⟨J₁, h2⟩)
    exact (Q.eq_of_mem_parts hC hB₀Q (hsub haU) (Q.mem_part ha₀t)) ▸
      hsub (subset_union_left (P.blockMin_mem ⟨I₁, h1⟩))
  have hmin1_Q : P.blockMin ⟨I₁, h1⟩ ∈ Q.blockMinSet := by
    by_contra hnotQ
    have hle : a₀ ≤ P.blockMin ⟨I₁, h1⟩ :=
      min'_le _ _ (mem_sdiff.mpr ⟨mem_blockMinSet_iff.mpr ⟨⟨I₁, h1⟩, rfl⟩, hnotQ⟩)
    rw [← hlab₁] at hle
    exact not_le_of_gt hlt12 hle
  have hmin1_eq : P.blockMin ⟨I₁, h1⟩ = m₀ := by
    have hQp : Q.part (P.blockMin ⟨I₁, h1⟩) = Q.part a₀ := Q.part_eq_of_mem hB₀Q h12_mem
    have h1Q : Q.blockMin ⟨Q.part (P.blockMin ⟨I₁, h1⟩),
        Q.part_mem.mpr (Q.blockMinSet_subset hmin1_Q)⟩ = P.blockMin ⟨I₁, h1⟩ :=
      mem_blockMinSet_part_eq hmin1_Q
    have hsub_eq :
        (⟨Q.part (P.blockMin ⟨I₁, h1⟩), Q.part_mem.mpr (Q.blockMinSet_subset hmin1_Q)⟩ :
          ↥Q.parts) = ⟨Q.part a₀, hB₀Q⟩ := Subtype.ext hQp
    rw [← h1Q]; exact congrArg Q.blockMin hsub_eq
  have hI_eq : I₁ = P.part m₀ := by rw [← hmin1_eq, P.part_blockMin]
  subst hI_eq hJ_eq; rfl

/-- **Unique rising maximal chain theorem (generic linear order)**: for every `P ≤ Q` in
`Finpartition t` (`t : Finset β`, `[LinearOrder β]`), there exists a unique maximal chain `c` from
`P` to `Q` whose Björner label sequence `chainLabels c` is weakly increasing. -/
theorem existsUnique_rising_chain_Icc {P Q : Finpartition t} (hPQ : P ≤ Q) :
    ∃! c : List (Finpartition t), IsMaximalChainIcc P Q c ∧ (chainLabels c).IsChain (· ≤ ·) := by
  suffices h : ∀ n : ℕ, ∀ P Q : Finpartition t, P ≤ Q → #P.parts - #Q.parts = n →
      ∃! c : List (Finpartition t), IsMaximalChainIcc P Q c ∧ (chainLabels c).IsChain (· ≤ ·) from
    h (#P.parts - #Q.parts) P Q hPQ rfl
  intro n; induction n with
  | zero =>
    intro P Q hPQ hn
    obtain rfl : P = Q := eq_of_le_of_card_parts_le hPQ (by omega)
    refine ⟨[P], ⟨isMaximalChainIcc_singleton P, by simp⟩, fun c ⟨hc, _⟩ ↦ ?_⟩
    have hlen : c.length = 1 := by rw [length_of_isMaximalChainIcc hc, Nat.sub_self]
    cases c with
    | nil => simp at hlen
    | cons x xs =>
      cases xs with
      | nil => rw [Option.some.inj hc.1]
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro P Q hPQ hn
    have hlt : P < Q := lt_of_le_of_ne hPQ fun heq ↦ by subst heq; simp at hn
    obtain ⟨hI₀, hJ₀, hne, hMQ, hlab, huniq⟩ := unique_first_step_rising hlt
    set P₁ := P.mergeParts hI₀ hJ₀
    set a₀ := (P.blockMinSet \ Q.blockMinSet).min' (blockMinSet_sdiff_nonempty_of_lt hlt)
    have ha₀_sdiff : a₀ ∈ P.blockMinSet \ Q.blockMinSet :=
      min'_mem _ (blockMinSet_sdiff_nonempty_of_lt hlt)
    have hcard₁ : #P₁.parts - #Q.parts = k := by
      have h1 : #P₁.parts + 1 = #P.parts := P.card_parts_mergeParts_add_one hI₀ hJ₀ hne
      have h2 : #Q.parts ≤ #P₁.parts := by
        by_cases heq : P₁ = Q
        · rw [heq]
        · exact (card_parts_lt_of_lt (lt_of_le_of_ne hMQ heq)).le
      omega
    obtain ⟨c₁, ⟨hc₁, hrising₁⟩, hc₁_uniq⟩ := ih P₁ Q hMQ hcard₁
    obtain ⟨x₁, xs₁, rfl⟩ : ∃ x₁ xs₁, c₁ = x₁ :: xs₁ :=
      List.exists_cons_of_ne_nil fun h ↦ by simp [IsMaximalChainIcc, h] at hc₁
    have hx₁ : P₁ = x₁ := (Option.some.inj hc₁.1).symm; subst hx₁
    have hch_step : ((chainLabels (P :: P₁ :: xs₁))).IsChain (· ≤ ·) := by
      have hcov₀ : P ⋖ P₁ := covBy_of_mergeParts_aux P hI₀ hJ₀ hne
      rw [chainLabels_cons_cons_of_covBy xs₁ hcov₀,
        Option.some.inj ((bjornerLabel_of_covBy hcov₀).symm.trans hlab)]
      cases hcl : chainLabels (P₁ :: xs₁) with
      | nil => exact List.isChain_singleton a₀
      | cons b bs =>
        rw [List.isChain_cons_cons]
        refine ⟨?_, by rwa [hcl] at hrising₁⟩
        have hb_mem : b ∈ P₁.blockMinSet \ Q.blockMinSet := by
          rw [← chainLabels_toFinset_of_isMaximalChainIcc hc₁]
          exact List.mem_toFinset.mpr (hcl ▸ List.mem_cons_self)
        exact min'_le _ b (mem_sdiff.mpr
          ⟨blockMinSet_anti (P.le_mergeParts hI₀ hJ₀) (mem_sdiff.mp hb_mem).1,
            (mem_sdiff.mp hb_mem).2⟩)
    refine ⟨P :: P₁ :: xs₁, ⟨isMaximalChainIcc_cons_cons.mpr
        ⟨covBy_of_mergeParts_aux P hI₀ hJ₀ hne, hc₁⟩, hch_step⟩, ?_⟩
    intro c ⟨hc, hrising⟩
    cases c with
    | nil => simp [IsMaximalChainIcc] at hc
    | cons x xs =>
      cases xs with
      | nil => have hlen := length_of_isMaximalChainIcc hc; simp [hn] at hlen
      | cons y ys =>
        have hx : x = P := Option.some.inj hc.1; rw [hx] at hc hrising ⊢
        obtain ⟨hcovy, hcy⟩ := isMaximalChainIcc_cons_cons.mp hc
        have hyQ : y ≤ Q := le_of_isMaximalChainIcc hcy
        obtain ⟨b₀, hb₀⟩ : ∃ b₀, bjornerLabel P y = some b₀ := ⟨_, bjornerLabel_of_covBy hcovy⟩
        have hb₀_eq : b₀ = (P.blockMinSet \ y.blockMinSet).min'
            (blockMinSet_sdiff_nonempty_of_lt hcovy.lt) :=
          Option.some.inj (hb₀.symm.trans (bjornerLabel_of_covBy hcovy))
        have hb₀_mem : b₀ ∈ P.blockMinSet \ Q.blockMinSet := by
          have hfin := chainLabels_toFinset_of_isMaximalChainIcc hc
          rw [chainLabels_cons_cons_of_covBy ys hcovy, List.toFinset_cons] at hfin
          rw [← hfin]; exact mem_insert.mpr (Or.inl hb₀_eq)
        have hb₀_le : b₀ ≤ a₀ := by
          have ha₀_in : a₀ ∈ (chainLabels (P :: y :: ys)).toFinset := by
            rw [chainLabels_toFinset_of_isMaximalChainIcc hc]; exact ha₀_sdiff
          rw [chainLabels_cons_cons_of_covBy ys hcovy, ← hb₀_eq] at ha₀_in hrising
          rcases List.mem_toFinset.mp ha₀_in |> List.mem_cons.mp with rfl | ha₀_tail
          · exact le_rfl
          · exact (List.pairwise_cons.mp hrising.pairwise).1 a₀ ha₀_tail
        have hy_eq : y = P₁ := huniq y hcovy hyQ
          (hb₀.trans (congrArg some (le_antisymm hb₀_le (min'_le _ b₀ hb₀_mem))))
        subst hy_eq
        rw [chainLabels_cons_cons_of_covBy ys hcovy] at hrising
        exact congrArg (P :: ·) (hc₁_uniq (P₁ :: ys) ⟨hcy, hrising.tail⟩)

/-- **Unique rising maximal chain theorem (integer labels)**: for `P ≤ Q` in `Finpartition u`
(`u : Finset (Fin ℓ)`), there exists a unique maximal chain `c` from `P` to `Q` along which
`chainLabelsNat c` is weakly increasing. -/
theorem existsUnique_rising_chain_Icc_nat {ℓ : ℕ} {u : Finset (Fin ℓ)}
    {P Q : Finpartition u} (hPQ : P ≤ Q) :
    ∃! c : List (Finpartition u), IsMaximalChainIcc P Q c ∧ (chainLabelsNat c).IsChain (· ≤ ·) := by
  obtain ⟨c, ⟨hc, hr⟩, huniq⟩ := existsUnique_rising_chain_Icc hPQ
  have hiff : ∀ c' : List (Finpartition u), IsMaximalChainIcc P Q c' →
      ((chainLabelsNat c').IsChain (· ≤ ·) ↔ (chainLabels c').IsChain (· ≤ ·)) := by
    intro c' hc'
    rw [chainLabelsNat_eq_map_of_isChain hc'.2.2, List.isChain_map]
    constructor
    · exact fun h ↦ h.imp fun a b hab ↦
        Fin.le_def.mpr (by change (a.1 : ℤ) + 1 ≤ (b.1 : ℤ) + 1 at hab; omega)
    · exact fun h ↦ h.imp fun a b hab ↦ by have := Fin.le_def.mp hab; omega
  exact ⟨c, ⟨hc, (hiff c hc).mpr hr⟩, fun c' ⟨hc', hr'⟩ ↦ huniq c' ⟨hc', (hiff c' hc').mp hr'⟩⟩

private lemma list_ofFn_isMaximalChainIcc {P Q : Finpartition t} {n : ℕ}
    (f : Fin (n + 1) → Finpartition t)
    (hf0 : f 0 = P) (hf1 : f ⟨n, Nat.lt_succ_self n⟩ = Q)
    (hcov : ∀ i : Fin n, f i.castSucc ⋖ f i.succ) :
    IsMaximalChainIcc P Q (List.ofFn f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact Nat.zero_lt_succ n),
      List.getElem_ofFn]; exact congrArg some hf0
  · rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact Nat.lt_succ_self n),
      List.getElem_ofFn]; exact congrArg some hf1
  · rw [List.isChain_iff_getElem]
    intro i hi; rw [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]; exact hcov ⟨i, by omega⟩

private lemma getElem_chainLabels_ofFn {n : ℕ} (g : Fin (n + 1) → Finpartition t)
    (hg : ∀ i : Fin n, g i.castSucc ⋖ g i.succ) (k : Fin n) :
    bjornerLabel (g k.castSucc) (g k.succ) =
      some ((chainLabels (List.ofFn g))[k.1]'(by
        have hch : (List.ofFn g).IsChain (· ⋖ ·) := List.isChain_iff_getElem.mpr fun i hi ↦ by
          rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; exact hg ⟨i, by omega⟩
        rw [length_chainLabels_of_isChain hch, List.length_ofFn, Nat.add_sub_cancel]
        exact k.2)) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    have hof₁ : List.ofFn g = g 0 :: List.ofFn (fun i : Fin (m + 1) ↦ g i.succ) :=
      List.ofFn_succ
    have hof₂ : List.ofFn (fun i : Fin (m + 1) ↦ g i.succ) =
        g 1 :: List.ofFn (fun i : Fin m ↦ g i.succ.succ) := List.ofFn_succ
    have hg0 : g 0 ⋖ g 1 := hg 0
    have hcl : chainLabels (List.ofFn g) =
        ((g 0).blockMinSet \ (g 1).blockMinSet).min'
          (blockMinSet_sdiff_nonempty_of_lt hg0.lt) ::
            chainLabels (List.ofFn (fun i : Fin (m + 1) ↦ g i.succ)) := by
      rw [hof₁, hof₂, chainLabels_cons_cons_of_covBy _ hg0, ← hof₂]
    induction k using Fin.cases with
    | zero =>
      have hlhs : bjornerLabel (g (0 : Fin (m + 1)).castSucc) (g (0 : Fin (m + 1)).succ) =
          bjornerLabel (g 0) (g 1) := rfl
      rw [hlhs, bjornerLabel_of_covBy hg0]; congr 1
      simp only [hcl, Fin.val_zero, List.getElem_cons_zero]
    | succ j =>
      have hstep := ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ) j
      have hlhs : bjornerLabel (g j.succ.castSucc) (g j.succ.succ) =
          bjornerLabel (g j.castSucc.succ) (g j.succ.succ) := rfl
      rw [hlhs, hstep]; congr 1
      simp only [hcl, Fin.val_succ, List.getElem_cons_succ]

/-- **Unique rising maximal chain theorem (`Fin`-indexed)**: for every `P ≤ Q` in `Finpartition t`,
there exists a unique covering chain `f : Fin (#P.parts - #Q.parts + 1) → Finpartition t` from
`P` to `Q` with weakly increasing `bjornerLabel`. -/
theorem existsUnique_rising_finChain_Icc {P Q : Finpartition t} (hPQ : P ≤ Q) :
    ∃! f : Fin (#P.parts - #Q.parts + 1) → Finpartition t,
      f 0 = P ∧ f ⟨#P.parts - #Q.parts, Nat.lt_succ_self _⟩ = Q ∧
      (∀ i : Fin (#P.parts - #Q.parts), f i.castSucc ⋖ f i.succ) ∧
      (∀ i j : Fin (#P.parts - #Q.parts), i ≤ j →
        ∃ a b : β, bjornerLabel (f i.castSucc) (f i.succ) = some a ∧
          bjornerLabel (f j.castSucc) (f j.succ) = some b ∧ a ≤ b) := by
  set n := #P.parts - #Q.parts
  obtain ⟨c, ⟨hc, hr⟩, huniq⟩ := existsUnique_rising_chain_Icc hPQ
  have hlen : c.length = n + 1 := length_of_isMaximalChainIcc hc
  let f : Fin (n + 1) → Finpartition t := fun i ↦ c[i.1]'(by omega)
  have hf0 : f 0 = P := by
    have h0 := hc.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < c.length),
      Option.some.injEq] at h0; exact h0
  have hf1 : f ⟨n, Nat.lt_succ_self n⟩ = Q := by
    have hl := hc.2.1
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega : n < c.length), Option.some.injEq] at hl; exact hl
  have hcov : ∀ i : Fin n, f i.castSucc ⋖ f i.succ := fun i ↦
    (List.isChain_iff_getElem.mp hc.2.2) i.1 (by omega)
  have hof : List.ofFn f = c :=
    List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i _ _ ↦ by rw [List.getElem_ofFn]
  have hmono : ∀ i j : Fin n, i ≤ j →
      ∃ a b : β, bjornerLabel (f i.castSucc) (f i.succ) = some a ∧
        bjornerLabel (f j.castSucc) (f j.succ) = some b ∧ a ≤ b := by
    have hlen_cl : (chainLabels c).length = n := by
      rw [length_chainLabels_of_isChain hc.2.2, hlen, Nat.add_sub_cancel]
    have hget_cl : ∀ k : Fin n, bjornerLabel (f k.castSucc) (f k.succ) =
        some ((chainLabels c)[k.1]'(by rw [hlen_cl]; exact k.2)) := fun k ↦ by
      have hk := getElem_chainLabels_ofFn f hcov k; simp only [hof] at hk; exact hk
    intro i j hij
    refine ⟨(chainLabels c)[i.1]'(by rw [hlen_cl]; exact i.2),
      (chainLabels c)[j.1]'(by rw [hlen_cl]; exact j.2), hget_cl i, hget_cl j, ?_⟩
    rcases eq_or_lt_of_le (Fin.le_def.mp hij) with heq | hlt
    · simp_rw [heq]; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hr.pairwise) i.1 j.1 (by omega) (by omega) hlt
  refine ⟨f, ⟨hf0, hf1, hcov, hmono⟩, fun g ⟨hg0, hg1, hgcov, hgmono⟩ ↦ ?_⟩
  have hcg : IsMaximalChainIcc P Q (List.ofFn g) := list_ofFn_isMaximalChainIcc g hg0 hg1 hgcov
  have hlen_g : (chainLabels (List.ofFn g)).length = n := by
    rw [length_chainLabels_of_isChain hcg.2.2, List.length_ofFn, Nat.add_sub_cancel]
  have hgr : (chainLabels (List.ofFn g)).IsChain (· ≤ ·) := by
    rw [List.isChain_iff_getElem]; intro i hi; rw [hlen_g] at hi
    obtain ⟨a, b, ha, hb, hab⟩ := hgmono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Nat.le_succ i)
    rw [getElem_chainLabels_ofFn g hgcov ⟨i, by omega⟩, Option.some.injEq] at ha
    rw [getElem_chainLabels_ofFn g hgcov ⟨i + 1, hi⟩, Option.some.injEq] at hb
    rwa [ha, hb]
  have heq_list : List.ofFn g = c := huniq (List.ofFn g) ⟨hcg, hgr⟩
  funext i
  have hget := congrArg (fun l : List (Finpartition t) ↦ l[i.1]?) heq_list
  have hi1 : i.1 < (List.ofFn g).length := by rw [List.length_ofFn]; exact i.2
  have hi2 : i.1 < c.length := by rw [hlen]; exact i.2
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, List.getElem_ofFn,
    Option.some.injEq] at hget; exact hget

/-- **Unique rising maximal chain theorem (`Fin`-indexed, integer labels)**: for every `P ≤ Q` in
`Finpartition u` (`u : Finset (Fin ℓ)`), there exists a unique covering chain
`f : Fin (#P.parts - #Q.parts + 1) → Finpartition u` from `P` to `Q` along which `bjornerLabelNat`
is monotone. -/
theorem existsUnique_rising_finChain_Icc_nat {ℓ : ℕ} {u : Finset (Fin ℓ)}
    {P Q : Finpartition u} (hPQ : P ≤ Q) :
    ∃! f : Fin (#P.parts - #Q.parts + 1) → Finpartition u,
      f 0 = P ∧ f ⟨#P.parts - #Q.parts, Nat.lt_succ_self _⟩ = Q ∧
      (∀ i : Fin (#P.parts - #Q.parts), f i.castSucc ⋖ f i.succ) ∧
      Monotone (fun i : Fin (#P.parts - #Q.parts) ↦
        bjornerLabelNat (f i.castSucc) (f i.succ)) := by
  obtain ⟨f, ⟨hf0, hf1, hcov, hmono⟩, huniq⟩ := existsUnique_rising_finChain_Icc hPQ
  have hmono_nat : Monotone
      (fun i : Fin (#P.parts - #Q.parts) ↦ bjornerLabelNat (f i.castSucc) (f i.succ)) := by
    intro i j hij; obtain ⟨a, b, ha, hb, hab⟩ := hmono i j hij; dsimp only
    rw [bjornerLabelNat_eq_of_bjornerLabel_eq_some ha,
      bjornerLabelNat_eq_of_bjornerLabel_eq_some hb]
    have := Fin.le_def.mpr hab; omega
  refine ⟨f, ⟨hf0, hf1, hcov, hmono_nat⟩, fun g ⟨hg0, hg1, hgcov, hgmono⟩ ↦ huniq g ?_⟩
  refine ⟨hg0, hg1, hgcov, fun i j hij ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, bjornerLabel (g i.castSucc) (g i.succ) = some a :=
    ⟨_, bjornerLabel_of_covBy (hgcov i)⟩
  obtain ⟨b, hb⟩ : ∃ b, bjornerLabel (g j.castSucc) (g j.succ) = some b :=
    ⟨_, bjornerLabel_of_covBy (hgcov j)⟩
  have hnat : bjornerLabelNat (g i.castSucc) (g i.succ) ≤
      bjornerLabelNat (g j.castSucc) (g j.succ) := hgmono hij
  rw [bjornerLabelNat_eq_of_bjornerLabel_eq_some ha,
    bjornerLabelNat_eq_of_bjornerLabel_eq_some hb] at hnat
  exact ⟨a, b, ha, hb, Fin.le_def.mp (by omega)⟩

end ChainLabels

end MaximalChains

end Finpartition

namespace HyperplaneArrangement

open Finset

section Witnesses

private lemma mem_part_pairPartition_fin3 {a b x y : Fin 3} :
    y ∈ (Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) a b
      (Finset.subset_univ _)).part x ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases hxa : x = a
  · subst hxa
    rw [Finpartition.part_pairPartition, Finset.mem_insert, Finset.mem_singleton]; tauto
  · by_cases hxb : x = b
    · subst hxb
      rw [Finpartition.part_eq_of_mem _ (Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)),
        Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [Finpartition.part_eq_of_mem _ (Finpartition.mem_parts_pairPartition.mpr
          (Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxa, hxb]⟩, rfl⟩))
        (Finset.mem_singleton_self x), Finset.mem_singleton]; tauto

private lemma fin3_ext_parts {P Q : Finpartition (Finset.univ : Finset (Fin 3))}
    (h01 : (1 : Fin 3) ∈ P.part 0 ↔ (1 : Fin 3) ∈ Q.part 0)
    (h02 : (2 : Fin 3) ∈ P.part 0 ↔ (2 : Fin 3) ∈ Q.part 0)
    (h12 : (2 : Fin 3) ∈ P.part 1 ↔ (2 : Fin 3) ∈ Q.part 1) : P = Q := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  have h10 := Finpartition.mem_part_comm.trans (h01.trans Finpartition.mem_part_comm)
  have h20 := Finpartition.mem_part_comm.trans (h02.trans Finpartition.mem_part_comm)
  have h21 := Finpartition.mem_part_comm.trans (h12.trans Finpartition.mem_part_comm)
  obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
  all_goals
    obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
    all_goals simp only [P.mem_part (Finset.mem_univ _), Q.mem_part (Finset.mem_univ _),
      h01, h02, h12, h10, h20, h21]

private def finpartitionFin3Tag (P : Finpartition (Finset.univ : Finset (Fin 3))) : Fin 5 :=
  if (1 : Fin 3) ∈ P.part 0 then
    if (2 : Fin 3) ∈ P.part 0 then 4 else 1
  else
    if (2 : Fin 3) ∈ P.part 0 then 2
    else if (2 : Fin 3) ∈ P.part 1 then 3 else 0

private noncomputable def fin3FinpartitionOfTag :
    Fin 5 → Finpartition (Finset.univ : Finset (Fin 3))
  | 0 => ⊥
  | 1 => Finpartition.pairPartition Finset.univ 0 1 (Finset.subset_univ _)
  | 2 => Finpartition.pairPartition Finset.univ 0 2 (Finset.subset_univ _)
  | 3 => Finpartition.pairPartition Finset.univ 1 2 (Finset.subset_univ _)
  | 4 => ⊤

private lemma fin3FinpartitionOfTag_left_inv
    (P : Finpartition (Finset.univ : Finset (Fin 3))) :
    fin3FinpartitionOfTag (finpartitionFin3Tag P) = P := by
  have htrans (x y z : Fin 3) (hxy : x ∈ P.part y) (hyz : y ∈ P.part z) : x ∈ P.part z :=
    P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ z)) hyz ▸ hxy
  by_cases h01 : (1 : Fin 3) ∈ P.part 0 <;> by_cases h02 : (2 : Fin 3) ∈ P.part 0 <;>
    by_cases h12 : (2 : Fin 3) ∈ P.part 1 <;>
    simp only [finpartitionFin3Tag, h01, h02, h12, ↓reduceIte, fin3FinpartitionOfTag]
  · exact fin3_ext_parts (by simp [Finpartition.part_top, h01])
      (by simp [Finpartition.part_top, h02]) (by simp [Finpartition.part_top, h12])
  · exact absurd (htrans 2 0 1 h02 (Finpartition.mem_part_comm.mp h01)) h12
  · exact absurd (htrans 2 1 0 h12 h01) h02
  · exact fin3_ext_parts (by simp [h01]) (by simp [h02])
      (by simp [mem_part_pairPartition_fin3, h12])
  · exact absurd (htrans 1 2 0 (Finpartition.mem_part_comm.mp h12) h02) h01
  · exact fin3_ext_parts (by simp [h01]) (by simp [h02])
      (by simp [mem_part_pairPartition_fin3, h12])
  · exact fin3_ext_parts (by simp [mem_part_pairPartition_fin3, h01])
      (by simp [mem_part_pairPartition_fin3, h02]) (by simp [h12])
  · exact fin3_ext_parts (by simp [Finpartition.part_bot, h01])
      (by simp [Finpartition.part_bot, h02]) (by simp [Finpartition.part_bot, h12])

private noncomputable def finpartitionFin3EquivFin5 :
    Finpartition (Finset.univ : Finset (Fin 3)) ≃ Fin 5 where
  toFun := finpartitionFin3Tag
  invFun := fin3FinpartitionOfTag
  left_inv := fin3FinpartitionOfTag_left_inv
  right_inv i := by
    fin_cases i <;>
      simp [fin3FinpartitionOfTag, finpartitionFin3Tag, Finpartition.part_bot,
        Finpartition.part_top, mem_part_pairPartition_fin3]

private lemma chain_bot_pair_top_fin3 {b c : Fin 3} (hb0 : 0 ≠ b) (hc0 : 0 ≠ c) (hbc : b ≠ c) :
    let P := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 b (Finset.subset_univ _)
    Finpartition.IsMaximalChainIcc ⊥ ⊤ [⊥, P, ⊤] ∧
    Finpartition.chainLabelsNat [⊥, P, ⊤] = [(b.1 : ℤ) + 1, (c.1 : ℤ) + 1] := by
  intro P
  have hbot0 : ({0} : Finset (Fin 3)) ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have hbotb : ({b} : Finset (Fin 3)) ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨b, Finset.mem_univ b, rfl⟩
  have hm0 : (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).mergeParts hbot0 hbotb = P := by
    refine Finpartition.ext (Finset.ext fun B ↦ ?_)
    rw [Finpartition.parts_mergeParts, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase,
      Finpartition.mem_bot_iff, Finpartition.mem_parts_pairPartition]
    constructor
    · rintro (rfl | ⟨hBb, hB0, x, -, rfl⟩)
      · exact Or.inl (by ext y; simp)
      · refine Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hB0 (by subst h; rfl), fun h ↦ hBb (by subst h; rfl)⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl (by ext y; simp)
      · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hx
        refine Or.inr ⟨fun h ↦ hx.2 ?_, fun h ↦ hx.1 ?_, x, Finset.mem_univ _, rfl⟩ <;>
          [have := congrArg (b ∈ ·) h; have := congrArg (0 ∈ ·) h] <;> simp_all
  have hP0 : ({0, b} : Finset (Fin 3)) ∈ P.parts :=
    Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl)
  have hPc : ({c} : Finset (Fin 3)) ∈ P.parts :=
    Finpartition.mem_parts_pairPartition.mpr
      (Or.inr ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hc0.symm, hbc.symm]⟩, rfl⟩)
  have hmtop : P.mergeParts hP0 hPc = ⊤ := by
    apply Finpartition.eq_top_of_mem_parts
    rw [Finpartition.parts_mergeParts]
    convert Finset.mem_insert_self _ _
    ext x
    have hx : x = 0 ∨ x = b ∨ x = c :=
      (by decide : ∀ x b c : Fin 3, 0 ≠ b → 0 ≠ c → b ≠ c → x = 0 ∨ x = b ∨ x = c)
        x b c hb0 hc0 hbc
    rcases hx with rfl | rfl | rfl <;> simp
  have hne1 : ({0} : Finset (Fin 3)) ≠ {b} := fun h ↦ hb0 (Finset.singleton_injective h)
  have hne2 : ({0, b} : Finset (Fin 3)) ≠ {c} := fun h ↦ by
    have : c ∈ ({0, b} : Finset (Fin 3)) := h ▸ Finset.mem_singleton_self c
    simp [hc0.symm, hbc.symm] at this
  have hcov1 : (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) ⋖ P :=
    hm0 ▸ Finpartition.covBy_of_mergeParts_aux _ hbot0 hbotb hne1
  have hcov2 : P ⋖ (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) :=
    hmtop ▸ Finpartition.covBy_of_mergeParts_aux _ hP0 hPc hne2
  have hlab1 : Finpartition.bjornerLabelNat ⊥ P = (b.1 : ℤ) + 1 := by
    rw [← hm0, Finpartition.bjornerLabelNat_mergeParts _ hbot0 hbotb hne1]
    simp [Finpartition.blockMin_def]
  have hlab2 : Finpartition.bjornerLabelNat P ⊤ = (c.1 : ℤ) + 1 := by
    rw [← hmtop, Finpartition.bjornerLabelNat_mergeParts _ hP0 hPc hne2]
    have hmP0 : P.blockMin ⟨{0, b}, hP0⟩ = 0 :=
      le_antisymm (Finpartition.blockMin_le _ _ (by simp)) (Fin.zero_le _)
    have hmPc : P.blockMin ⟨{c}, hPc⟩ = c := by simp [Finpartition.blockMin_def]
    rw [hmP0, hmPc, max_eq_right (Fin.zero_le c)]
  refine ⟨⟨rfl, rfl, List.isChain_cons_cons.mpr ⟨hcov1, List.isChain_cons_cons.mpr
    ⟨hcov2, List.isChain_singleton _⟩⟩⟩, ?_⟩
  rw [Finpartition.chainLabelsNat_cons_cons, Finpartition.chainLabelsNat_cons_cons,
    Finpartition.chainLabelsNat_singleton, hlab1, hlab2]

/-- Non-vacuity witness on `Fin 3` over any field `K`:
`Flat (braidCentral K 3)` has `5` flats, `braidCentral K 3` has `3` hyperplanes, every
hyperplane flat maps to a 2-block partition of rank `1`, `⊥` and `⊤` map to partitions of `3` and
`1` blocks respectively, and `[⊥, {0,1}|2, ⊤]` vs `[⊥, {0,2}|1, ⊤]` illustrate a rising vs
non-rising maximal chain with labels `[2, 3]` and `[3, 2]`. -/
theorem braidFlatOrderIsoFinpartition_fin_three (K : Type*) [Field K] :
    (braidCentral K 3).card = 3 ∧
    Fintype.card (Flat (braidCentral K 3)) = 5 ∧
    (∀ H, ∀ (hH : H ∈ braidCentral K 3),
      (Flat.ofHyperplane (braidCentral K 3) hH).rank = 1 ∧
      #(braidFlatOrderIsoFinpartition K 3 (Flat.ofHyperplane (braidCentral K 3) hH)).parts = 2) ∧
    ((⊥ : Flat (braidCentral K 3)).rank = 0 ∧
      #(braidFlatOrderIsoFinpartition K 3 (⊥ : Flat (braidCentral K 3))).parts = 3) ∧
    ((⊤ : Flat (braidCentral K 3)).rank = 2 ∧
      #(braidFlatOrderIsoFinpartition K 3 (⊤ : Flat (braidCentral K 3))).parts = 1) ∧
    (let P₀₁ := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 1 (Finset.subset_univ _)
     let P₀₂ := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 2 (Finset.subset_univ _)
     Finpartition.IsMaximalChainIcc ⊥ ⊤ [⊥, P₀₁, ⊤] ∧
     Finpartition.chainLabelsNat [⊥, P₀₁, ⊤] = [2, 3] ∧
     (Finpartition.chainLabelsNat [⊥, P₀₁, ⊤]).IsChain (· ≤ ·) ∧
     Finpartition.IsMaximalChainIcc ⊥ ⊤ [⊥, P₀₂, ⊤] ∧
     Finpartition.chainLabelsNat [⊥, P₀₂, ⊤] = [3, 2] ∧
     ¬ (Finpartition.chainLabelsNat [⊥, P₀₂, ⊤]).IsChain (· ≤ ·)) := by
  have hcardA : (braidCentral K 3).card = 3 := by rw [card_braidCentral]; decide
  have hcardF : Fintype.card (Flat (braidCentral K 3)) = 5 := by
    rw [Fintype.card_congr (braidFlatOrderIsoFinpartition K 3).toEquiv,
      Fintype.card_congr finpartitionFin3EquivFin5, Fintype.card_fin]
  have hatoms : ∀ H, ∀ (hH : H ∈ braidCentral K 3),
      (Flat.ofHyperplane (braidCentral K 3) hH).rank = 1 ∧
      #(braidFlatOrderIsoFinpartition K 3 (Flat.ofHyperplane (braidCentral K 3) hH)).parts = 2 := by
    intro H hH
    refine ⟨Flat.rank_ofHyperplane (braidCentral K 3) hH, ?_⟩
    have hr := rank_braidFlat_add_card_parts (Flat.ofHyperplane (braidCentral K 3) hH)
    rw [Flat.rank_ofHyperplane] at hr
    omega
  have hbot : (⊥ : Flat (braidCentral K 3)).rank = 0 ∧
      #(braidFlatOrderIsoFinpartition K 3 (⊥ : Flat (braidCentral K 3))).parts = 3 := by
    refine ⟨Flat.rank_bot (braidCentral K 3), ?_⟩
    rw [OrderIso.map_bot, Finpartition.card_bot]; decide
  have htop : (⊤ : Flat (braidCentral K 3)).rank = 2 ∧
      #(braidFlatOrderIsoFinpartition K 3 (⊤ : Flat (braidCentral K 3))).parts = 1 := by
    have hparts : #(braidFlatOrderIsoFinpartition K 3 (⊤ : Flat (braidCentral K 3))).parts = 1 := by
      rw [OrderIso.map_top, Finpartition.parts_top (by decide), Finset.card_singleton]
    refine ⟨?_, hparts⟩
    have hr := rank_braidFlat_add_card_parts (⊤ : Flat (braidCentral K 3))
    rw [hparts] at hr
    omega
  obtain ⟨hc01, hl01⟩ :=
    chain_bot_pair_top_fin3 (b := 1) (c := 2) (by decide) (by decide) (by decide)
  obtain ⟨hc02, hl02⟩ :=
    chain_bot_pair_top_fin3 (b := 2) (c := 1) (by decide) (by decide) (by decide)
  refine ⟨hcardA, hcardF, hatoms, hbot, htop,
    hc01, hl01, by rw [hl01]; decide, hc02, hl02, by rw [hl02]; decide⟩

end Witnesses

end HyperplaneArrangement
