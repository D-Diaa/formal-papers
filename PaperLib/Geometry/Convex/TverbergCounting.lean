module

public import PaperLib.Geometry.Convex.ConeDensity
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Geometry.Convex.Tverberg
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Tverberg, Conic Tverberg, and Reay Partition Counting and Sierksma's Conjecture

Unordered partition-counting theory on `Finpartition Finset.univ` in real vector spaces and
`EuclideanSpace ℝ (Fin d)`:

- **Unordered Tverberg, conic Tverberg, and Reay partitions** (`Convex.IsTverbergPartition`,
  `Convex.IsConicTverbergPartition`, `Convex.IsReayPartition`, `Convex.reindexFinpartition`,
  `Convex.IsTverbergPartition.isReayPartition`,
  `Convex.exists_isReayPartition_not_isTverbergPartition`).
- **Partition counts and Radon uniqueness** (`Convex.tverbergCount`, `Convex.conicTverbergCount`,
  `Convex.exists_isTverbergPartition`, `Convex.tverbergCount_pos`, `Convex.radonRelationSubmodule`,
  `Convex.finrank_radonRelationSubmodule_of_inGeneralPosition`,
  `Convex.apply_ne_zero_of_mem_radonRelationSubmodule`,
  `Convex.existsUnique_radonRelation_of_inGeneralPosition`,
  `Convex.existsUnique_isTverbergPartition_two_of_inGeneralPosition`,
  `Convex.parts_eq_of_isTverbergPartition_two_of_inGeneralPosition`,
  `Convex.tverbergCount_two_of_inGeneralPosition`).
- **Linear general position and extremal counts** (`Convex.IsLinearGeneralPosition`,
  `Convex.exists_isLinearGeneralPosition`, `Convex.tverbergMinCount`, `Convex.tverbergMaxCount`,
  `Convex.conicTverbergMaxCount`, `Convex.exists_tverbergCount_eq_tverbergMinCount`,
  `Convex.exists_inGeneralPosition_tverbergCount_eq_tverbergMaxCount`,
  `Convex.exists_isLinearGeneralPosition_conicTverbergCount_eq_conicTverbergMaxCount`,
  `Convex.tverbergMaxCount_two`, `Convex.tverbergMinCount_le_tverbergCount_of_card_ge`).
- **Sierksma's conjecture** (`Convex.SierksmaConjectureAt`, `Convex.SierksmaConjecture`,
  `Convex.sierksmaConjectureAt_zero_left`, `Convex.sierksmaConjectureAt_one_right`,
  `Convex.sierksmaConjectureAt_two_right`, `Convex.not_sierksmaConjectureAt_zero_right`,
  `Convex.SierksmaConjecture.factorial_pow_le_tverbergCount`).
- **Roudneff's open-half-space equivalence and conic-to-affine projection**
  (`Convex.isConicTverbergPartition_openHalfSpace_iff`,
  `Convex.conicTverbergCount_eq_tverbergCount_of_pos_linearMap`,
  `Convex.exists_isConicTverbergPartition_of_pos_linearMap`,
  `Convex.conicTverbergCount_pos_of_pos_linearMap`,
  `Convex.conicTverbergCount_le_tverbergMaxCount_of_origin_notMem_convexHull`,
  `Convex.exists_isLinearGeneralPosition_origin_notMem_and_conicTverbergCount_pos`,
  `Convex.one_le_conicTverbergMaxCount`).
-/

@[expose] public section

open Function Set Finset
open scoped Pointwise

namespace Convex

/-! ### Reindexing `Finpartition Finset.univ` and finite-set hull helpers -/

/-- Order isomorphism `Finset ι' ≃o Finset ι` induced by `e : ι' ≃ ι`. -/
def finsetOrderIso {ι ι' : Type*} (e : ι' ≃ ι) : Finset ι' ≃o Finset ι where
  toFun s := s.map e.toEmbedding
  invFun t := t.map e.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp
  map_rel_iff' := by intro s t; simp

/-- Equivalence between finite partitions of `Finset.univ : Finset ι'` and `Finset.univ : Finset ι`
induced by `e : ι' ≃ ι`. -/
def reindexFinpartition {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) : Finpartition (Finset.univ : Finset ι') ≃ Finpartition (Finset.univ : Finset ι)
    where
  toFun Q := (Q.map (finsetOrderIso e)).copy (Finset.map_univ_equiv e)
  invFun P := (P.map (finsetOrderIso e.symm)).copy (Finset.map_univ_equiv e.symm)
  left_inv Q := Finpartition.ext <| Finset.ext fun s ↦ by
    change s ∈ (Q.parts.map (finsetOrderIso e).toOrderEmbedding.toEmbedding).map
      (finsetOrderIso e.symm).toOrderEmbedding.toEmbedding ↔ s ∈ Q.parts
    simp only [Finset.mem_map]
    refine ⟨?_, fun hs ↦ ⟨_, ⟨s, hs, rfl⟩, (finsetOrderIso e).left_inv s⟩⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; convert hu; ext x; simp [finsetOrderIso]
  right_inv P := Finpartition.ext <| Finset.ext fun t ↦ by
    change t ∈ (P.parts.map (finsetOrderIso e.symm).toOrderEmbedding.toEmbedding).map
      (finsetOrderIso e).toOrderEmbedding.toEmbedding ↔ t ∈ P.parts
    simp only [Finset.mem_map]
    refine ⟨?_, fun ht ↦ ⟨_, ⟨t, ht, rfl⟩, (finsetOrderIso e).right_inv t⟩⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; convert hu; ext y; simp [finsetOrderIso]

@[simp]
theorem mem_parts_reindexFinpartition_iff {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (Q : Finpartition (Finset.univ : Finset ι'))
    (A : Finset ι) :
    A ∈ (reindexFinpartition e Q).parts ↔ A.map e.symm.toEmbedding ∈ Q.parts := by
  change A ∈ Q.parts.map (finsetOrderIso e).toOrderEmbedding.toEmbedding ↔ _
  rw [Finset.mem_map]
  exact ⟨fun ⟨B, hB, hBA⟩ ↦ by rw [← hBA]; convert hB; ext x; simp [finsetOrderIso],
    fun hA ↦ ⟨A.map e.symm.toEmbedding, hA, by ext y; simp [finsetOrderIso]⟩⟩

@[simp]
theorem card_parts_reindexFinpartition {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (Q : Finpartition (Finset.univ : Finset ι')) :
    (reindexFinpartition e Q).parts.card = Q.parts.card :=
  Finset.card_map _

@[simp]
theorem reindexFinpartition_symm {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) :
    (reindexFinpartition e).symm = reindexFinpartition e.symm := rfl

private lemma image_comp_equiv_map_symm {E ι ι' : Type*} (e : ι' ≃ ι) (f : ι → E) (A : Finset ι) :
    (f ∘ e) '' ((A.map e.symm.toEmbedding : Finset ι') : Set ι') = f '' (A : Set ι) := by
  ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding,
    Function.comp_apply]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hfz⟩ ↦ ⟨z, hz, by simpa using hfz⟩,
    fun ⟨z, hz, hfz⟩ ↦ ⟨e.symm z, ⟨z, hz, rfl⟩, by simpa using hfz⟩⟩

private lemma image_map_equiv {E ι ι' : Type*} (e : ι' ≃ ι) (f : ι → E) (B : Finset ι') :
    f '' ((B.map e.toEmbedding : Finset ι) : Set ι) = (f ∘ e) '' (B : Set ι') := by
  rw [Finset.coe_map, Equiv.coe_toEmbedding, Set.image_image]; rfl

private lemma affineEquiv_image_convexHull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E ≃ᵃ[ℝ] F) (s : Set E) :
    φ '' convexHull ℝ s = convexHull ℝ (φ '' s) := by
  simpa using AffineMap.image_convexHull φ.toAffineMap s

private lemma mem_convexHull_image_finset_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ι → E) (A : Finset ι) (x : E) :
    x ∈ convexHull ℝ (f '' (A : Set ι)) ↔
      ∃ w : A → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a : A, w a = 1 ∧ ∑ a : A, w a • f a.1 = x := by
  have hrange : f '' (A : Set ι) = Set.range (fun a : A ↦ f a.1) := by ext y; simp
  rw [hrange, convexHull_range_eq_exists_affineCombination]
  refine ⟨?_, fun ⟨w, hw0, hw1, hsum⟩ ↦ ⟨Finset.univ, w, fun a _ ↦ hw0 a, hw1, by
    rwa [affineCombination_eq_linear_combination Finset.univ (fun a : A ↦ f a.1) w hw1]⟩⟩
  rintro ⟨s, w, hw0, hw1, hcomb⟩; classical
  refine ⟨fun a ↦ if a ∈ s then w a else 0,
    fun a ↦ by dsimp only; split_ifs with ha; exacts [hw0 a ha, le_rfl],
    by rw [Finset.sum_ite_mem, Finset.univ_inter, hw1], ?_⟩
  rw [affineCombination_eq_linear_combination s (fun a : A ↦ f a.1) w hw1] at hcomb
  simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  exact hcomb

private lemma mem_posConeSpan_image_finset_iff {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : ι → E) (A : Finset ι) (x : E) :
    x ∈ posConeSpan (f '' (A : Set ι)) ↔
      ∃ c : A → ℝ, (∀ a, 0 ≤ c a) ∧ x = ∑ a : A, c a • f a.1 := by
  rw [show f '' (A : Set ι) = Set.range (fun a : A ↦ f a.1) by ext y; simp,
    mem_posConeSpan_range_iff]

private lemma map_mem_posConeSpan {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) {S : Set E} {x : E} (hx : x ∈ posConeSpan S) :
    L x ∈ posConeSpan (L '' S) := by
  obtain ⟨c, hc_supp, hc0, rfl⟩ := mem_posConeSpan_iff.mp hx
  rw [Finsupp.sum, map_sum]
  exact (PointedCone.hull ℝ (L '' S)).sum_mem fun y hy ↦ by
    rw [map_smul]; exact smul_mem_posConeSpan (hc0 y) (subset_posConeSpan _ ⟨y, hc_supp hy, rfl⟩)

/-! ### Unordered Tverberg, conic Tverberg, and Reay partitions -/

/-- `P` is an unordered **Tverberg `r`-partition** of `f : ι → E` if `P` has `r` parts whose image
convex hulls share a common point. -/
def IsTverbergPartition {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι]
    (f : ι → E) (r : ℕ) (P : Finpartition (Finset.univ : Finset ι)) : Prop :=
  P.parts.card = r ∧ (⋂ A ∈ P.parts, convexHull ℝ (f '' (A : Set ι))).Nonempty

/-- `P` is an unordered **conic Tverberg `r`-partition** of `f : ι → E` if `P` has `r` parts
sharing a common nonzero vector in `Convex.posConeSpan (f '' A)`. -/
def IsConicTverbergPartition {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [DecidableEq ι] (f : ι → E) (r : ℕ) (P : Finpartition (Finset.univ : Finset ι)) :
    Prop :=
  P.parts.card = r ∧ ∃ x : E, x ≠ 0 ∧ ∀ A ∈ P.parts, x ∈ posConeSpan (f '' (A : Set ι))

/-- `P` is an unordered **Reay `r`-partition** of `f : ι → E` if `P` has `r` parts whose image
convex hulls intersect pairwise. -/
def IsReayPartition {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι]
    (f : ι → E) (r : ℕ) (P : Finpartition (Finset.univ : Finset ι)) : Prop :=
  P.parts.card = r ∧
    ∀ A ∈ P.parts, ∀ B ∈ P.parts,
      (convexHull ℝ (f '' (A : Set ι)) ∩ convexHull ℝ (f '' (B : Set ι))).Nonempty

section PartitionAPI

variable {E F ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Definitional unfolding of `Convex.IsTverbergPartition`. -/
theorem isTverbergPartition_def [AddCommGroup E] [Module ℝ E]
    (f : ι → E) (r : ℕ) (P : Finpartition (Finset.univ : Finset ι)) :
    IsTverbergPartition f r P =
      (P.parts.card = r ∧ (⋂ A ∈ P.parts, convexHull ℝ (f '' (A : Set ι))).Nonempty) := rfl

theorem isTverbergPartition_iff [AddCommGroup E] [Module ℝ E]
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)} :
    IsTverbergPartition f r P ↔
      P.parts.card = r ∧ (⋂ A ∈ P.parts, convexHull ℝ (f '' (A : Set ι))).Nonempty := Iff.rfl

/-- Definitional unfolding of `Convex.IsConicTverbergPartition`. -/
theorem isConicTverbergPartition_def [AddCommMonoid E] [Module ℝ E]
    (f : ι → E) (r : ℕ) (P : Finpartition (Finset.univ : Finset ι)) :
    IsConicTverbergPartition f r P =
      (P.parts.card = r ∧ ∃ x : E, x ≠ 0 ∧ ∀ A ∈ P.parts, x ∈ posConeSpan (f '' (A : Set ι))) :=
  rfl

theorem isConicTverbergPartition_iff [AddCommMonoid E] [Module ℝ E]
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)} :
    IsConicTverbergPartition f r P ↔
      P.parts.card = r ∧ ∃ x : E, x ≠ 0 ∧ ∀ A ∈ P.parts, x ∈ posConeSpan (f '' (A : Set ι)) :=
  Iff.rfl

/-- Definitional unfolding of `Convex.IsReayPartition`. -/
theorem isReayPartition_def [AddCommGroup E] [Module ℝ E]
    (f : ι → E) (r : ℕ) (P : Finpartition (Finset.univ : Finset ι)) :
    IsReayPartition f r P =
      (P.parts.card = r ∧ ∀ A ∈ P.parts, ∀ B ∈ P.parts,
        (convexHull ℝ (f '' (A : Set ι)) ∩ convexHull ℝ (f '' (B : Set ι))).Nonempty) := rfl

theorem isReayPartition_iff [AddCommGroup E] [Module ℝ E]
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)} :
    IsReayPartition f r P ↔
      P.parts.card = r ∧ ∀ A ∈ P.parts, ∀ B ∈ P.parts,
        (convexHull ℝ (f '' (A : Set ι)) ∩ convexHull ℝ (f '' (B : Set ι))).Nonempty := Iff.rfl

/-- Reindexing invariance of `Convex.IsTverbergPartition` along `e : ι' ≃ ι`. -/
theorem isTverbergPartition_comp_equiv_iff [AddCommGroup E] [Module ℝ E] (e : ι' ≃ ι)
    {f : ι → E} {r : ℕ} {Q : Finpartition (Finset.univ : Finset ι')} :
    IsTverbergPartition (f ∘ e) r Q ↔ IsTverbergPartition f r (reindexFinpartition e Q) := by
  simp only [isTverbergPartition_iff, card_parts_reindexFinpartition]
  refine and_congr_right fun _ ↦ ?_
  rw [show (⋂ A ∈ (reindexFinpartition e Q).parts, convexHull ℝ (f '' (A : Set ι))) =
      ⋂ B ∈ Q.parts, convexHull ℝ ((f ∘ e) '' (B : Set ι')) by
    ext x; simp only [Set.mem_iInter, mem_parts_reindexFinpartition_iff]
    refine ⟨fun h B hB ↦ ?_, fun h A hA ↦ ?_⟩
    · have h1 := h (B.map e.toEmbedding) (by convert hB; ext y; simp)
      rwa [image_map_equiv] at h1
    · have h1 := h (A.map e.symm.toEmbedding) hA
      rwa [image_comp_equiv_map_symm] at h1]

/-- Transport a Tverberg `r`-partition along `e : ι' ≃ ι`. -/
theorem IsTverbergPartition.reindex [AddCommGroup E] [Module ℝ E]
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)}
    (hP : IsTverbergPartition f r P) (e : ι' ≃ ι) :
    IsTverbergPartition (f ∘ e) r ((reindexFinpartition e).symm P) := by
  rwa [isTverbergPartition_comp_equiv_iff, Equiv.apply_symm_apply]

/-- Invariance of `Convex.IsTverbergPartition` under an affine equivalence. -/
theorem isTverbergPartition_affineEquiv_comp_iff [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E ≃ᵃ[ℝ] F)
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)} :
    IsTverbergPartition (φ ∘ f) r P ↔ IsTverbergPartition f r P := by
  simp only [isTverbergPartition_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨φ.symm y, Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨φ x, Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩⟩
  · have hyA := Set.mem_iInter₂.mp hy A hA
    rw [Set.image_comp, ← affineEquiv_image_convexHull φ] at hyA
    obtain ⟨z, hz, rfl⟩ := hyA; simpa using hz
  · rw [Set.image_comp, ← affineEquiv_image_convexHull φ]
    exact ⟨x, Set.mem_iInter₂.mp hx A hA, rfl⟩

/-- Transport a Tverberg `r`-partition along `φ : E ≃ᵃ[ℝ] F`. -/
theorem IsTverbergPartition.affineEquiv_comp [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)}
    (hP : IsTverbergPartition f r P) (φ : E ≃ᵃ[ℝ] F) : IsTverbergPartition (φ ∘ f) r P :=
  (isTverbergPartition_affineEquiv_comp_iff φ).mpr hP

/-- Reindexing invariance of `Convex.IsConicTverbergPartition` along `e : ι' ≃ ι`. -/
theorem isConicTverbergPartition_comp_equiv_iff [AddCommMonoid E] [Module ℝ E] (e : ι' ≃ ι)
    {f : ι → E} {r : ℕ} {Q : Finpartition (Finset.univ : Finset ι')} :
    IsConicTverbergPartition (f ∘ e) r Q ↔
      IsConicTverbergPartition f r (reindexFinpartition e Q) := by
  simp only [isConicTverbergPartition_iff, card_parts_reindexFinpartition,
    mem_parts_reindexFinpartition_iff]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h A hA ↦ ?_, fun h B hB ↦ ?_⟩
  · have h1 := h (A.map e.symm.toEmbedding) hA; rwa [image_comp_equiv_map_symm] at h1
  · have h1 := h (B.map e.toEmbedding) (by convert hB; ext y; simp); rwa [image_map_equiv] at h1

/-- Transport a conic Tverberg `r`-partition along `e : ι' ≃ ι`. -/
theorem IsConicTverbergPartition.reindex [AddCommMonoid E] [Module ℝ E]
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)}
    (hP : IsConicTverbergPartition f r P) (e : ι' ≃ ι) :
    IsConicTverbergPartition (f ∘ e) r ((reindexFinpartition e).symm P) := by
  rwa [isConicTverbergPartition_comp_equiv_iff, Equiv.apply_symm_apply]

/-- Invariance of `Convex.IsConicTverbergPartition` under a linear equivalence. -/
theorem isConicTverbergPartition_linearEquiv_comp_iff [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (ψ : E ≃ₗ[ℝ] F)
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)} :
    IsConicTverbergPartition (ψ ∘ f) r P ↔ IsConicTverbergPartition f r P := by
  simp only [isConicTverbergPartition_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy0, hy⟩ ↦
    ⟨ψ.symm y, fun h ↦ hy0 (by simpa using congrArg ψ h), fun A hA ↦ ?_⟩,
    fun ⟨x, hx0, hx⟩ ↦
    ⟨ψ x, fun h ↦ hx0 (ψ.injective (h.trans ψ.map_zero.symm)), fun A hA ↦ ?_⟩⟩
  · convert map_mem_posConeSpan ψ.symm.toLinearMap (hy A hA) using 2; ext z; simp
  · rw [Set.image_comp]; exact map_mem_posConeSpan ψ.toLinearMap (hx A hA)

/-- Transport a conic Tverberg `r`-partition along `ψ : E ≃ₗ[ℝ] F`. -/
theorem IsConicTverbergPartition.linearEquiv_comp [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)}
    (hP : IsConicTverbergPartition f r P) (ψ : E ≃ₗ[ℝ] F) : IsConicTverbergPartition (ψ ∘ f) r P :=
  (isConicTverbergPartition_linearEquiv_comp_iff ψ).mpr hP

/-- Reindexing invariance of `Convex.IsReayPartition` along `e : ι' ≃ ι`. -/
theorem isReayPartition_comp_equiv_iff [AddCommGroup E] [Module ℝ E] (e : ι' ≃ ι)
    {f : ι → E} {r : ℕ} {Q : Finpartition (Finset.univ : Finset ι')} :
    IsReayPartition (f ∘ e) r Q ↔ IsReayPartition f r (reindexFinpartition e Q) := by
  simp only [isReayPartition_iff, card_parts_reindexFinpartition,
    mem_parts_reindexFinpartition_iff]
  refine and_congr_right fun _ ↦ ⟨fun h A hA B hB ↦ ?_, fun h A' hA' B' hB' ↦ ?_⟩
  · have h1 := h (A.map e.symm.toEmbedding) hA (B.map e.symm.toEmbedding) hB
    rwa [image_comp_equiv_map_symm, image_comp_equiv_map_symm] at h1
  · have h1 := h (A'.map e.toEmbedding) (by convert hA'; ext y; simp)
      (B'.map e.toEmbedding) (by convert hB'; ext y; simp)
    rwa [image_map_equiv, image_map_equiv] at h1

/-- Transport a Reay `r`-partition along `e : ι' ≃ ι`. -/
theorem IsReayPartition.reindex [AddCommGroup E] [Module ℝ E]
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)}
    (hP : IsReayPartition f r P) (e : ι' ≃ ι) :
    IsReayPartition (f ∘ e) r ((reindexFinpartition e).symm P) := by
  rwa [isReayPartition_comp_equiv_iff, Equiv.apply_symm_apply]

/-- Invariance of `Convex.IsReayPartition` under an affine equivalence. -/
theorem isReayPartition_affineEquiv_comp_iff [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E ≃ᵃ[ℝ] F)
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)} :
    IsReayPartition (φ ∘ f) r P ↔ IsReayPartition f r P := by
  simp only [isReayPartition_iff]
  refine and_congr_right fun _ ↦ ⟨fun h A hA B hB ↦ ?_, fun h A hA B hB ↦ ?_⟩
  · obtain ⟨y, hyA, hyB⟩ := h A hA B hB
    rw [Set.image_comp, ← affineEquiv_image_convexHull φ] at hyA hyB
    obtain ⟨x₁, hx₁, rfl⟩ := hyA; obtain ⟨x₂, hx₂, heq⟩ := hyB
    exact ⟨x₁, hx₁, φ.injective heq ▸ hx₂⟩
  · obtain ⟨x, hxA, hxB⟩ := h A hA B hB
    refine ⟨φ x, ?_, ?_⟩ <;>
      (rw [Set.image_comp, ← affineEquiv_image_convexHull φ]; exact ⟨x, by assumption, rfl⟩)

/-- Every Tverberg `r`-partition is a Reay `r`-partition. -/
theorem IsTverbergPartition.isReayPartition [AddCommGroup E] [Module ℝ E]
    {f : ι → E} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)}
    (hP : IsTverbergPartition f r P) : IsReayPartition f r P :=
  ⟨hP.1, fun A hA B hB ↦
    let ⟨x, hx⟩ := hP.2; ⟨x, Set.mem_iInter₂.mp hx A hA, Set.mem_iInter₂.mp hx B hB⟩⟩

end PartitionAPI

/-- **Separation of Reay and Tverberg partitions**: there exist an injective `f : Fin 6 → ℝ²` and
a `3`-partition `P` of `Fin 6` with `IsReayPartition f 3 P` and `¬ IsTverbergPartition f 3 P`. -/
theorem exists_isReayPartition_not_isTverbergPartition :
    ∃ (f : Fin 6 → EuclideanSpace ℝ (Fin 2)) (P : Finpartition (Finset.univ : Finset (Fin 6))),
      Function.Injective f ∧ IsReayPartition f 3 P ∧ ¬ IsTverbergPartition f 3 P := by
  let pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦ WithLp.toLp 2 ![a, b]
  let f : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    ![pt (-1) 0, pt 2 0, pt 0 (-1), pt 0 2, pt 2 (-1), pt (-1) 2]
  let A : Fin 3 → Finset (Fin 6) := ![{0, 1}, {2, 3}, {4, 5}]
  let parts : Finset (Finset (Fin 6)) := {{0, 1}, {2, 3}, {4, 5}}
  have hparts_eq : parts = Finset.univ.image A := by decide
  have hunique : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ∃! t, t ∈ parts ∧ i ∈ t := fun i _ ↦ by
    have hmem_parts : ∀ {t : Finset (Fin 6)}, t ∈ parts →
        t = {0, 1} ∨ t = {2, 3} ∨ t = {4, 5} := fun ht ↦ by simpa [parts] using ht
    fin_cases i
    · exact ⟨{0, 1}, by decide, fun t ⟨ht, hi⟩ ↦ by
        rcases hmem_parts ht with rfl | rfl | rfl <;> simp at hi ⊢⟩
    · exact ⟨{0, 1}, by decide, fun t ⟨ht, hi⟩ ↦ by
        rcases hmem_parts ht with rfl | rfl | rfl <;> simp at hi ⊢⟩
    · exact ⟨{2, 3}, by decide, fun t ⟨ht, hi⟩ ↦ by
        rcases hmem_parts ht with rfl | rfl | rfl <;> simp at hi ⊢⟩
    · exact ⟨{2, 3}, by decide, fun t ⟨ht, hi⟩ ↦ by
        rcases hmem_parts ht with rfl | rfl | rfl <;> simp at hi ⊢⟩
    · exact ⟨{4, 5}, by decide, fun t ⟨ht, hi⟩ ↦ by
        rcases hmem_parts ht with rfl | rfl | rfl <;> simp at hi ⊢⟩
    · exact ⟨{4, 5}, by decide, fun t ⟨ht, hi⟩ ↦ by
        rcases hmem_parts ht with rfl | rfl | rfl <;> simp at hi ⊢⟩
  let P := Finpartition.ofExistsUnique parts (fun p _ ↦ Finset.subset_univ p) hunique (by decide)
  have hP_card : P.parts.card = 3 := by change parts.card = 3; decide
  have hinj : Function.Injective f := fun i j hij ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp hij) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hij) 1
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h0 h1; norm_num [f, pt])
  have hcomb : ∀ {k : Fin 3} {i j : Fin 6} {p : EuclideanSpace ℝ (Fin 2)} (t : ℝ),
      i ∈ A k → j ∈ A k → 0 ≤ t → t ≤ 1 →
      (∀ m : Fin 2, p m = (1 - t) * (f i) m + t * (f j) m) →
      p ∈ convexHull ℝ (f '' (A k : Set (Fin 6))) := fun {k i j p} t hi hj ht0 ht1 hp ↦ by
    have hpeq : p = (1 - t) • f i + t • f j := by ext m; exact hp m
    rw [hpeq]
    refine (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Set.mem_image_of_mem f hi))
      (subset_convexHull ℝ _ (Set.mem_image_of_mem f hj)) ?_
    rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have h00_0 := hcomb (k := 0) (i := 0) (j := 1) (p := pt 0 0) (1 / 3)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m ↦ by fin_cases m <;> norm_num [f, pt])
  have h00_1 := hcomb (k := 1) (i := 2) (j := 3) (p := pt 0 0) (1 / 3)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m ↦ by fin_cases m <;> norm_num [f, pt])
  have h10_0 := hcomb (k := 0) (i := 0) (j := 1) (p := pt 1 0) (2 / 3)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m ↦ by fin_cases m <;> norm_num [f, pt])
  have h10_2 := hcomb (k := 2) (i := 4) (j := 5) (p := pt 1 0) (1 / 3)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m ↦ by fin_cases m <;> norm_num [f, pt])
  have h01_1 := hcomb (k := 1) (i := 2) (j := 3) (p := pt 0 1) (2 / 3)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m ↦ by fin_cases m <;> norm_num [f, pt])
  have h01_2 := hcomb (k := 2) (i := 4) (j := 5) (p := pt 0 1) (2 / 3)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m ↦ by fin_cases m <;> norm_num [f, pt])
  refine ⟨f, P, hinj, ⟨hP_card, fun B hB C hC ↦ ?_⟩, ?_⟩
  · change B ∈ parts at hB; change C ∈ parts at hC; rw [hparts_eq] at hB hC
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hC
    fin_cases a <;> fin_cases b
    exacts [⟨pt 0 0, h00_0, h00_0⟩, ⟨pt 0 0, h00_0, h00_1⟩, ⟨pt 1 0, h10_0, h10_2⟩,
      ⟨pt 0 0, h00_1, h00_0⟩, ⟨pt 0 0, h00_1, h00_1⟩, ⟨pt 0 1, h01_1, h01_2⟩,
      ⟨pt 1 0, h10_2, h10_0⟩, ⟨pt 0 1, h01_2, h01_1⟩, ⟨pt 1 0, h10_2, h10_2⟩]
  · rintro ⟨_, x, hx⟩
    let π₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap
    let π₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap
    have hmem : ∀ k : Fin 3, x ∈ convexHull ℝ (f '' (A k : Set (Fin 6))) := fun k ↦
      Set.mem_iInter₂.mp hx (A k) (by
        change A k ∈ parts; rw [hparts_eq]; exact Finset.mem_image_of_mem A (Finset.mem_univ k))
    have hc0 : π₁ x = 0 := convexHull_min
      (by rintro _ ⟨i, hi, rfl⟩; rcases (by simpa [A] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
        rfl) ((convex_singleton (0 : ℝ)).linear_preimage π₁) (hmem 0)
    have hc1 : π₀ x = 0 := convexHull_min
      (by rintro _ ⟨i, hi, rfl⟩; rcases (by simpa [A] using hi : i = 2 ∨ i = 3) with rfl | rfl <;>
        rfl) ((convex_singleton (0 : ℝ)).linear_preimage π₀) (hmem 1)
    have hc2 : (π₀ + π₁) x = 1 := convexHull_min
      (by rintro _ ⟨i, hi, rfl⟩; rcases (by simpa [A] using hi : i = 4 ∨ i = 5) with rfl | rfl <;>
        (simp only [Set.mem_preimage, Set.mem_singleton_iff, LinearMap.add_apply]
         simp [π₀, π₁, f, pt]; norm_num))
      ((convex_singleton (1 : ℝ)).linear_preimage (π₀ + π₁)) (hmem 2)
    change x 1 = 0 at hc0; change x 0 = 0 at hc1; change x 0 + x 1 = 1 at hc2; linarith

/-! ### Tverberg and conic Tverberg partition counts and Radon uniqueness -/

/-- The number of unordered Tverberg `r`-partitions of `f : ι → E`. -/
noncomputable def tverbergCount {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [DecidableEq ι] (f : ι → E) (r : ℕ) : ℕ :=
  Nat.card {P : Finpartition (Finset.univ : Finset ι) // IsTverbergPartition f r P}

/-- The number of unordered conic Tverberg `r`-partitions of `f : ι → E`. -/
noncomputable def conicTverbergCount {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [DecidableEq ι] (f : ι → E) (r : ℕ) : ℕ :=
  Nat.card {P : Finpartition (Finset.univ : Finset ι) // IsConicTverbergPartition f r P}

section CountInvariance

variable {E F ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Definitional unfolding of `Convex.tverbergCount`. -/
theorem tverbergCount_def [AddCommGroup E] [Module ℝ E] (f : ι → E) (r : ℕ) :
    tverbergCount f r =
      Nat.card {P : Finpartition (Finset.univ : Finset ι) // IsTverbergPartition f r P} := rfl

/-- Definitional unfolding of `Convex.conicTverbergCount`. -/
theorem conicTverbergCount_def [AddCommMonoid E] [Module ℝ E] (f : ι → E) (r : ℕ) :
    conicTverbergCount f r =
      Nat.card {P : Finpartition (Finset.univ : Finset ι) // IsConicTverbergPartition f r P} := rfl

/-- Invariance of `Convex.tverbergCount` under reindexing along `e : ι' ≃ ι`. -/
theorem tverbergCount_comp_equiv [AddCommGroup E] [Module ℝ E] (e : ι' ≃ ι) (f : ι → E) (r : ℕ) :
    tverbergCount (f ∘ e) r = tverbergCount f r :=
  Nat.card_congr ((reindexFinpartition e).subtypeEquiv fun _ ↦ isTverbergPartition_comp_equiv_iff e)

/-- Invariance of `Convex.conicTverbergCount` under reindexing along `e : ι' ≃ ι`. -/
theorem conicTverbergCount_comp_equiv [AddCommMonoid E] [Module ℝ E]
    (e : ι' ≃ ι) (f : ι → E) (r : ℕ) :
    conicTverbergCount (f ∘ e) r = conicTverbergCount f r :=
  Nat.card_congr
    ((reindexFinpartition e).subtypeEquiv fun _ ↦ isConicTverbergPartition_comp_equiv_iff e)

/-- Invariance of `Convex.tverbergCount` under an affine equivalence. -/
@[simp]
theorem tverbergCount_affineEquiv_comp [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E ≃ᵃ[ℝ] F) (f : ι → E) (r : ℕ) :
    tverbergCount (φ ∘ f) r = tverbergCount f r :=
  Nat.card_congr ((Equiv.refl _).subtypeEquiv fun _ ↦ isTverbergPartition_affineEquiv_comp_iff φ)

/-- Invariance of `Convex.conicTverbergCount` under a linear equivalence. -/
@[simp]
theorem conicTverbergCount_linearEquiv_comp [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (ψ : E ≃ₗ[ℝ] F) (f : ι → E) (r : ℕ) :
    conicTverbergCount (ψ ∘ f) r = conicTverbergCount f r :=
  Nat.card_congr
    ((Equiv.refl _).subtypeEquiv fun _ ↦ isConicTverbergPartition_linearEquiv_comp_iff ψ)

/-- The zero configuration admits no conic Tverberg `r`-partition for `r ≥ 1`. -/
theorem not_isConicTverbergPartition_zero [AddCommMonoid E] [Module ℝ E] {r : ℕ} (hr : 1 ≤ r)
    (P : Finpartition (Finset.univ : Finset ι)) :
    ¬ IsConicTverbergPartition (0 : ι → E) r P := by
  rintro ⟨hcard, x, hx0, hx⟩
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < P.parts.card)
  obtain ⟨c, -, rfl⟩ := (mem_posConeSpan_image_finset_iff (0 : ι → E) A x).mp (hx A hA)
  exact hx0 (by simp)

/-- For `r ≥ 1`, `conicTverbergCount 0 r = 0`. -/
@[simp]
theorem conicTverbergCount_zero_left [AddCommMonoid E] [Module ℝ E] {r : ℕ} (hr : 1 ≤ r) :
    conicTverbergCount (0 : ι → E) r = 0 := by
  have h : IsEmpty {P : Finpartition (Finset.univ : Finset ι) //
      IsConicTverbergPartition (0 : ι → E) r P} :=
    ⟨fun ⟨P, hP⟩ ↦ not_isConicTverbergPartition_zero hr P hP⟩
  exact Nat.card_eq_zero.mpr (Or.inl h)

private lemma tverbergCount_le_card_finpartition [AddCommGroup E] [Module ℝ E]
    (f : ι → E) (r : ℕ) :
    tverbergCount f r ≤ Fintype.card (Finpartition (Finset.univ : Finset ι)) := by
  classical
  rw [tverbergCount, Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _

private lemma conicTverbergCount_le_card_finpartition [AddCommMonoid E] [Module ℝ E]
    (f : ι → E) (r : ℕ) :
    conicTverbergCount f r ≤ Fintype.card (Finpartition (Finset.univ : Finset ι)) := by
  classical
  rw [conicTverbergCount, Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _

end CountInvariance

/-- **Unordered `Finpartition` form of Tverberg's theorem**: if `1 ≤ r` and
`(r - 1) * (Module.finrank ℝ E + 1) + 1 ≤ Fintype.card ι`, then `f` admits an unordered Tverberg
`r`-partition. -/
theorem exists_isTverbergPartition {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 1 ≤ r)
    (hcard : (r - 1) * (Module.finrank ℝ E + 1) + 1 ≤ Fintype.card ι) (f : ι → E) :
    ∃ P : Finpartition (Finset.univ : Finset ι), IsTverbergPartition f r P := by
  classical
  obtain ⟨Q, hQ_disj, hQ_ne, hQ_union, x, hx_inter⟩ := tverberg_partition hr hcard f
  let A : Fin r → Finset ι := fun k ↦ Finset.univ.filter (· ∈ Q k)
  have hA_coe : ∀ k : Fin r, (A k : Set ι) = Q k := fun k ↦ by ext i; simp [A]
  have hA_ne : ∀ k : Fin r, A k ≠ ∅ := fun k ↦ by
    obtain ⟨i, hi⟩ := hQ_ne k; exact Finset.Nonempty.ne_empty ⟨i, by simp [A, hi]⟩
  have hA_inj : Function.Injective A := fun k₁ k₂ heq ↦ by
    by_contra hne; obtain ⟨i, hi⟩ := hQ_ne k₁
    have hi₂ : i ∈ Q k₂ := by
      have : i ∈ A k₁ := by simp [A, hi]
      rw [heq] at this; simpa [A] using this
    exact Set.disjoint_left.mp (hQ_disj hne) hi hi₂
  let parts : Finset (Finset ι) := Finset.univ.image A
  have hunique : ∀ i ∈ (Finset.univ : Finset ι), ∃! t, t ∈ parts ∧ i ∈ t := fun i _ ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hQ_union.symm ▸ Set.mem_univ i)
    refine ⟨A k, ⟨Finset.mem_image_of_mem A (Finset.mem_univ k), by simp [A, hk]⟩, ?_⟩
    rintro B ⟨hB, hiB⟩; obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hB
    have him : i ∈ Q m := by simpa [A] using hiB
    exact congrArg A (by by_contra hne; exact Set.disjoint_left.mp (hQ_disj hne) him hk)
  have hempty : ∅ ∉ parts := fun h ↦ by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h; exact hA_ne k hk
  refine ⟨Finpartition.ofExistsUnique parts (fun p _ ↦ Finset.subset_univ p) hunique hempty, ?_,
    x, Set.mem_iInter₂.mpr fun B hB ↦ ?_⟩
  · change (Finset.univ.image A).card = r
    rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hB
    rw [hA_coe k]; exact Set.mem_iInter.mp hx_inter k

/-- **Positivity of `Convex.tverbergCount`** above Tverberg's bound. -/
theorem tverbergCount_pos {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 1 ≤ r)
    (hcard : (r - 1) * (Module.finrank ℝ E + 1) + 1 ≤ Fintype.card ι) (f : ι → E) :
    0 < tverbergCount f r := by
  obtain ⟨P, hP⟩ := exists_isTverbergPartition hr hcard f
  have : Nonempty {P : Finpartition (Finset.univ : Finset ι) // IsTverbergPartition f r P} :=
    ⟨⟨P, hP⟩⟩
  exact Nat.card_pos

/-- The **Radon relation submodule** `{w : ι → ℝ | ∑ i, w i = 0 ∧ ∑ i, w i • f i = 0}`. -/
def radonRelationSubmodule {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (f : ι → E) : Submodule ℝ (ι → ℝ) where
  carrier := {w : ι → ℝ | ∑ i, w i = 0 ∧ ∑ i, w i • f i = 0}
  add_mem' {u v} hu hv :=
    ⟨by simp [Finset.sum_add_distrib, hu.1, hv.1],
      by simp [add_smul, Finset.sum_add_distrib, hu.2, hv.2]⟩
  zero_mem' := by simp
  smul_mem' c {u} hu :=
    ⟨by simp [← Finset.mul_sum, hu.1], by
      change ∑ i, (c * u i) • f i = 0
      simp_rw [mul_smul]; rw [← Finset.smul_sum, hu.2, smul_zero]⟩

@[simp, grind =]
theorem mem_radonRelationSubmodule_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {f : ι → E} {w : ι → ℝ} :
    w ∈ radonRelationSubmodule f ↔ ∑ i, w i = 0 ∧ ∑ i, w i • f i = 0 := Iff.rfl

section RadonUniqueness

variable {d : ℕ} {f : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}

/-- Every nonzero Radon relation of `d + 2` points in `ℝ^d` in general position has nonvanishing
coordinates at every index. -/
theorem apply_ne_zero_of_mem_radonRelationSubmodule (hf : EuclideanSpace.InGeneralPosition f)
    {w : Fin (d + 2) → ℝ} (hw : w ∈ radonRelationSubmodule f) (hw_ne : w ≠ 0)
    (i : Fin (d + 2)) : w i ≠ 0 := by
  intro hwi
  let s : Finset (Fin (d + 2)) := Finset.univ.erase i
  have haff := (affineIndependent_iff_of_fintype ℝ (fun j : s ↦ f j.1)).mp (hf s (by simp [s]))
  have hw_sum : ∑ j : s, w j.1 = 0 := by
    rw [Finset.sum_coe_sort s]; have htot := hw.1
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwi, zero_add] at htot
  have hw_vsub : Finset.univ.weightedVSub (fun j : s ↦ f j.1) (fun j : s ↦ w j.1) = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum 0]
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]
    rw [Finset.sum_coe_sort s (fun k ↦ w k • f k)]; have htot := hw.2
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwi, zero_smul, zero_add] at htot
  have hall_zero := haff (fun j : s ↦ w j.1) hw_sum hw_vsub
  apply hw_ne; ext k
  by_cases hki : k = i
  · exact hki ▸ hwi
  · exact hall_zero ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩

/-- For `d + 2` points in `ℝ^d` in general position, `radonRelationSubmodule f` has
dimension `1`. -/
theorem finrank_radonRelationSubmodule_of_inGeneralPosition
    (hf : EuclideanSpace.InGeneralPosition f) :
    Module.finrank ℝ (radonRelationSubmodule f) = 1 := by
  let L₁ : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ i, w i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let L₂ : (Fin (d + 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun w ↦ ∑ i, w i • f i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let L := L₁.prod L₂
  have hker : LinearMap.ker L = radonRelationSubmodule f := by ext w; simp [L, L₁, L₂]
  have hge : 1 ≤ Module.finrank ℝ (radonRelationSubmodule f) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hr_le : Module.finrank ℝ (LinearMap.range L) ≤
        Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at hr_le
    rw [Module.finrank_pi, Fintype.card_fin, hker] at hrn; omega
  let ev₀ : radonRelationSubmodule f →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (0 : Fin (d + 2))).comp (radonRelationSubmodule f).subtype
  have hev_inj : Function.Injective ev₀ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw_ker; by_contra hw_ne
    exact apply_ne_zero_of_mem_radonRelationSubmodule hf w.2
      (Subtype.coe_ne_coe.mpr hw_ne) 0 hw_ker
  have hle : Module.finrank ℝ (radonRelationSubmodule f) ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hev_inj
  omega

/-- **Uniqueness of the normalized Radon relation** (`w 0 = 1`) in general position. -/
theorem existsUnique_radonRelation_of_inGeneralPosition (hf : EuclideanSpace.InGeneralPosition f) :
    ∃! w : Fin (d + 2) → ℝ, w ∈ radonRelationSubmodule f ∧ w 0 = 1 := by
  have hfin := finrank_radonRelationSubmodule_of_inGeneralPosition hf
  have hnt : Nontrivial (radonRelationSubmodule f) :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by rw [hfin]; exact zero_lt_one)
  obtain ⟨⟨w₀, hw₀⟩, hw₀_ne⟩ := exists_ne (0 : radonRelationSubmodule f)
  have hw₀0 : w₀ 0 ≠ 0 :=
    apply_ne_zero_of_mem_radonRelationSubmodule hf hw₀ (Subtype.coe_ne_coe.mpr hw₀_ne) 0
  refine ⟨(w₀ 0)⁻¹ • w₀,
    ⟨(radonRelationSubmodule f).smul_mem (w₀ 0)⁻¹ hw₀, inv_mul_cancel₀ hw₀0⟩, fun w ⟨hw, hw0⟩ ↦ ?_⟩
  by_contra hne
  exact apply_ne_zero_of_mem_radonRelationSubmodule hf
    ((radonRelationSubmodule f).sub_mem hw ((radonRelationSubmodule f).smul_mem (w₀ 0)⁻¹ hw₀))
    (sub_ne_zero.mpr hne) 0 (by simp [hw0, inv_mul_cancel₀ hw₀0])

private lemma eq_smul_of_mem_radonRelationSubmodule (hf : EuclideanSpace.InGeneralPosition f)
    {w u : Fin (d + 2) → ℝ} (hw : w ∈ radonRelationSubmodule f) (hw_ne : w ≠ 0)
    (hu : u ∈ radonRelationSubmodule f) : u = (u 0 * (w 0)⁻¹) • w := by
  have hw0 : w 0 ≠ 0 := apply_ne_zero_of_mem_radonRelationSubmodule hf hw hw_ne 0
  by_contra hne
  exact apply_ne_zero_of_mem_radonRelationSubmodule hf
    ((radonRelationSubmodule f).sub_mem hu ((radonRelationSubmodule f).smul_mem _ hw))
    (sub_ne_zero.mpr hne) 0 (by simp [mul_assoc, inv_mul_cancel₀ hw0])

/-- Every Tverberg `2`-partition of `f : Fin (d + 2) → ℝ^d` in general position has parts
`{i | 0 < w i}` and `{i | w i < 0}` for any nonzero `w ∈ radonRelationSubmodule f`. -/
theorem parts_eq_of_isTverbergPartition_two_of_inGeneralPosition
    (hf : EuclideanSpace.InGeneralPosition f)
    {w : Fin (d + 2) → ℝ} (hw : w ∈ radonRelationSubmodule f) (hw_ne : w ≠ 0)
    {P : Finpartition (Finset.univ : Finset (Fin (d + 2)))} (hP : IsTverbergPartition f 2 P) :
    P.parts = {Finset.univ.filter (fun i ↦ 0 < w i), Finset.univ.filter (fun i ↦ w i < 0)} := by
  obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp hP.1
  have hA_mem : A ∈ P.parts := hparts ▸ Finset.mem_insert_self A {B}
  have hB_mem : B ∈ P.parts := hparts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
  have hdisj : Disjoint A B := P.disjoint hA_mem hB_mem hAB
  have hunion : A ∪ B = Finset.univ := by
    have hsup := P.sup_parts
    rwa [hparts, Finset.sup_insert, Finset.sup_singleton, id_eq] at hsup
  obtain ⟨p, hp⟩ := hP.2
  obtain ⟨α, hα0, hα1, hαp⟩ :=
    (mem_convexHull_image_finset_iff f A p).mp (Set.mem_iInter₂.mp hp A hA_mem)
  obtain ⟨β, hβ0, hβ1, hβp⟩ :=
    (mem_convexHull_image_finset_iff f B p).mp (Set.mem_iInter₂.mp hp B hB_mem)
  let u : Fin (d + 2) → ℝ := fun i ↦
    if hiA : i ∈ A then α ⟨i, hiA⟩ else if hiB : i ∈ B then -β ⟨i, hiB⟩ else 0
  have huA : ∀ a : A, u a.1 = α a := fun a ↦ by simp [u, a.2]
  have huB : ∀ b : B, u b.1 = -β b := fun b ↦ by simp [u, Finset.disjoint_right.mp hdisj b.2, b.2]
  have hu_mem : u ∈ radonRelationSubmodule f := by
    rw [mem_radonRelationSubmodule_iff, ← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
    constructor
    · rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B]
      simp_rw [huA, huB, Finset.sum_neg_distrib, hα1, hβ1]
      exact add_neg_cancel 1
    · rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B]
      simp_rw [huA, huB, neg_smul, Finset.sum_neg_distrib, hαp, hβp]
      exact add_neg_cancel p
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have h1 : ∑ a : A, u a.1 = 0 := by simp [hu0]
    simp_rw [huA] at h1; linarith [hα1]
  have hu_all_ne := apply_ne_zero_of_mem_radonRelationSubmodule hf hu_mem hu_ne
  have hA_pos : A = Finset.univ.filter (fun i ↦ 0 < u i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hiA ↦ lt_of_le_of_ne (by simp [u, hiA, hα0]) (hu_all_ne i).symm, fun hpos ↦ ?_⟩
    by_contra hiA
    have hiB : i ∈ B := (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_left hiA
    linarith [show u i ≤ 0 by simp [u, hiA, hiB, hβ0 ⟨i, hiB⟩]]
  have hB_neg : B = Finset.univ.filter (fun i ↦ u i < 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hiB ↦ lt_of_le_of_ne
      (by simp [u, Finset.disjoint_right.mp hdisj hiB, hiB, hβ0]) (hu_all_ne i), fun hneg ↦ ?_⟩
    have hiA : i ∉ A := fun hiA ↦ by rw [hA_pos, Finset.mem_filter] at hiA; linarith [hiA.2]
    exact (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_left hiA
  have hu_smul := eq_smul_of_mem_radonRelationSubmodule hf hw hw_ne hu_mem
  set c : ℝ := u 0 * (w 0)⁻¹
  have hc_ne : c ≠ 0 := fun hc0 ↦ hu_ne (by simp [hu_smul, c, hc0])
  rw [hparts, hA_pos, hB_neg]
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · rw [show Finset.univ.filter (fun i ↦ 0 < u i) = Finset.univ.filter (fun i ↦ w i < 0) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_smul, Pi.smul_apply,
          smul_eq_mul]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg hc_neg h⟩,
      show Finset.univ.filter (fun i ↦ u i < 0) = Finset.univ.filter (fun i ↦ 0 < w i) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_smul, Pi.smul_apply,
          smul_eq_mul]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos hc_neg h⟩,
      Finset.pair_comm]
  · rw [show Finset.univ.filter (fun i ↦ 0 < u i) = Finset.univ.filter (fun i ↦ 0 < w i) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_smul, Pi.smul_apply,
          smul_eq_mul]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hc_pos h⟩,
      show Finset.univ.filter (fun i ↦ u i < 0) = Finset.univ.filter (fun i ↦ w i < 0) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_smul, Pi.smul_apply,
          smul_eq_mul]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc_pos h⟩]

/-- **Radon partition uniqueness**: every `f : Fin (d + 2) → EuclideanSpace ℝ (Fin d)` in general
position admits a unique unordered Tverberg `2`-partition. -/
theorem existsUnique_isTverbergPartition_two_of_inGeneralPosition
    (hf : EuclideanSpace.InGeneralPosition f) :
    ∃! P : Finpartition (Finset.univ : Finset (Fin (d + 2))), IsTverbergPartition f 2 P := by
  obtain ⟨w, ⟨hw, hw0⟩, -⟩ := existsUnique_radonRelation_of_inGeneralPosition hf
  have hw_ne : w ≠ 0 := fun h ↦ (zero_ne_one' ℝ) (by simpa [h] using hw0.symm)
  have hcard : (2 - 1) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) + 1 ≤
      Fintype.card (Fin (d + 2)) := by rw [finrank_euclideanSpace_fin, Fintype.card_fin]; omega
  obtain ⟨P, hP⟩ := exists_isTverbergPartition (by norm_num : 1 ≤ 2) hcard f
  refine ⟨P, hP, fun Q hQ ↦ Finpartition.ext ?_⟩
  rw [parts_eq_of_isTverbergPartition_two_of_inGeneralPosition hf hw hw_ne hQ,
    parts_eq_of_isTverbergPartition_two_of_inGeneralPosition hf hw hw_ne hP]

/-- Every `f : Fin (d + 2) → EuclideanSpace ℝ (Fin d)` in general position has
`tverbergCount f 2 = 1`. -/
theorem tverbergCount_two_of_inGeneralPosition (hf : EuclideanSpace.InGeneralPosition f) :
    tverbergCount f 2 = 1 := by
  obtain ⟨P, hP, huniq⟩ := existsUnique_isTverbergPartition_two_of_inGeneralPosition hf
  have : Unique {Q : Finpartition (Finset.univ : Finset (Fin (d + 2))) //
      IsTverbergPartition f 2 Q} :=
    { default := ⟨P, hP⟩, uniq := fun ⟨Q, hQ⟩ ↦ Subtype.ext (huniq Q hQ) }
  exact Nat.card_unique

end RadonUniqueness

/-! ### Linear general position and extremal counts `m(d, r)`, `M(d, r)`, `P(d, r)` -/

/-- `f : ι → E` is in **linear general position** if every subset `s : Finset ι` of size
`s.card ≤ Module.finrank ℝ E` is linearly independent over `ℝ`. -/
def IsLinearGeneralPosition {E ι : Type*} [AddCommGroup E] [Module ℝ E] (f : ι → E) : Prop :=
  ∀ s : Finset ι, s.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : s ↦ f i.1)

section LinearGPAPI

variable {E F ι ι' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Definitional unfolding of `Convex.IsLinearGeneralPosition`. -/
theorem isLinearGeneralPosition_def (f : ι → E) :
    IsLinearGeneralPosition f =
      (∀ s : Finset ι, s.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : s ↦ f i.1)) :=
  rfl

theorem isLinearGeneralPosition_iff {f : ι → E} :
    IsLinearGeneralPosition f ↔
      ∀ s : Finset ι, s.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : s ↦ f i.1) :=
  Iff.rfl

/-- Subsets of size `≤ Module.finrank ℝ E` of a family in linear general position are linearly
independent. -/
theorem IsLinearGeneralPosition.linearIndependent {f : ι → E} (hf : IsLinearGeneralPosition f)
    {s : Finset ι} (hs : s.card ≤ Module.finrank ℝ E) :
    LinearIndependent ℝ (fun i : s ↦ f i.1) := hf s hs

/-- Linear general position is preserved under precomposition with an injective map. -/
theorem IsLinearGeneralPosition.comp_injective {f : ι → E} (hf : IsLinearGeneralPosition f)
    {g : ι' → ι} (hg : Function.Injective g) : IsLinearGeneralPosition (f ∘ g) := fun s hs ↦
  (hf (s.map ⟨g, hg⟩) (by simpa using hs)).comp
    (fun i : s ↦ ⟨g i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩)
    (fun _ _ h ↦ Subtype.ext (hg (Subtype.mk.inj h)))

/-- Domain-equivalence invariance of `Convex.IsLinearGeneralPosition`. -/
theorem isLinearGeneralPosition_comp_equiv_iff (e : ι' ≃ ι) {f : ι → E} :
    IsLinearGeneralPosition (f ∘ e) ↔ IsLinearGeneralPosition f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Linear-equivalence invariance of `Convex.IsLinearGeneralPosition`. -/
theorem isLinearGeneralPosition_linearEquiv_comp_iff (ψ : E ≃ₗ[ℝ] F) {f : ι → E} :
    IsLinearGeneralPosition (ψ ∘ f) ↔ IsLinearGeneralPosition f := by
  simp only [isLinearGeneralPosition_iff, ← ψ.finrank_eq]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    LinearMap.linearIndependent_iff ψ.toLinearMap ψ.ker

/-- Transport linear general position along `ψ : E ≃ₗ[ℝ] F`. -/
theorem IsLinearGeneralPosition.linearEquiv_comp {f : ι → E} (hf : IsLinearGeneralPosition f)
    (ψ : E ≃ₗ[ℝ] F) : IsLinearGeneralPosition (ψ ∘ f) :=
  (isLinearGeneralPosition_linearEquiv_comp_iff ψ).mpr hf

end LinearGPAPI

private def vandermondeLinearConfig (d m : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ ((i.val : ℝ) + 1) ^ j.val

private lemma isLinearGeneralPosition_vandermondeLinearConfig (d m : ℕ) :
    IsLinearGeneralPosition (vandermondeLinearConfig d m) := by
  intro s hs; rw [finrank_euclideanSpace_fin] at hs
  let e : s ≃ Fin s.card := s.equivFin
  let t₀ : Fin s.card → ℝ := fun a ↦ (((e.symm a).1.val : ℝ) + 1)
  have ht₀_inj : Function.Injective t₀ := fun a b hab ↦ by
    have hval : ((e.symm a).1.val : ℝ) = ((e.symm b).1.val : ℝ) := by dsimp [t₀] at hab; linarith
    exact e.symm.injective (Subtype.ext (Fin.ext (Nat.cast_injective hval)))
  let g : Fin d → ℝ := fun j ↦
    if h : j.val < s.card then t₀ ⟨j.val, h⟩
    else (∑ l : Fin s.card, |t₀ l|) + (j.val + 1 : ℝ)
  have hg_lt : ∀ (a : Fin s.card) (b : ℕ), t₀ a < (∑ l : Fin s.card, |t₀ l|) + (b + 1 : ℝ) :=
    fun a b ↦ by
      have hle : t₀ a ≤ ∑ l, |t₀ l| := (le_abs_self _).trans
        (Finset.single_le_sum (fun l _ ↦ abs_nonneg (t₀ l)) (Finset.mem_univ a))
      linarith [show (0 : ℝ) < (b + 1 : ℝ) by positivity]
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    dsimp only [g] at hij; split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (ht₀_inj hij))
    · exact absurd hij (hg_lt ⟨i.val, hi⟩ j.val).ne
    · exact absurd hij.symm (hg_lt ⟨j.val, hj⟩ i.val).ne
    · exact Fin.ext (Nat.cast_injective (by linarith : (i.val : ℝ) = (j.val : ℝ)))
  have hfull : LinearIndependent ℝ
      (fun b : Fin d ↦ WithLp.toLp 2 (fun j : Fin d ↦ (g b) ^ j.val)) := by
    rw [Fintype.linearIndependent_iff]; intro w hw
    have hv : Matrix.vecMul w (Matrix.vandermonde g) = 0 := by
      ext j; simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde] using
        congr_fun (congr_arg WithLp.ofLp hw) j
    exact fun b ↦ congr_fun
      (Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hg_inj) hv) b
  let emb : s → Fin d := fun x ↦ Fin.castLE hs (e x)
  have hemb_inj : Function.Injective emb := fun x y h ↦ e.injective (Fin.castLE_injective hs h)
  have hcomp : ((fun b : Fin d ↦ WithLp.toLp 2 (fun j : Fin d ↦ (g b) ^ j.val)) ∘ emb) =
      fun x : s ↦ vandermondeLinearConfig d m x.1 := by
    ext x j
    have hlt : (emb x).val < s.card := by simp [emb, Fin.val_castLE]
    have hx : g (emb x) = ((x.1.val : ℝ) + 1) := by
      dsimp only [g]; split_ifs; simp [emb, Fin.val_castLE, t₀]
    simp [vandermondeLinearConfig, hx]
  simpa only [hcomp] using hfull.comp emb hemb_inj

/-- **Existence of configurations in linear general position** via Vandermonde powers. -/
theorem exists_isLinearGeneralPosition (d m : ℕ) :
    ∃ f : Fin m → EuclideanSpace ℝ (Fin d), IsLinearGeneralPosition f :=
  ⟨vandermondeLinearConfig d m, isLinearGeneralPosition_vandermondeLinearConfig d m⟩

/-- The **minimum Tverberg partition count** $m(d, r)$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def tverbergMinCount (d r : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
    c = tverbergCount f r}

/-- Definitional unfolding of `Convex.tverbergMinCount`. -/
theorem tverbergMinCount_def (d r : ℕ) :
    tverbergMinCount d r =
      sInf {c : ℕ | ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
        c = tverbergCount f r} := rfl

/-- The **maximum general-position Tverberg partition count** $M(d, r)$ in `ℝ^d`. -/
noncomputable def tverbergMaxCount (d r : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
    EuclideanSpace.InGeneralPosition f ∧ c = tverbergCount f r}

/-- Definitional unfolding of `Convex.tverbergMaxCount`. -/
theorem tverbergMaxCount_def (d r : ℕ) :
    tverbergMaxCount d r =
      sSup {c : ℕ | ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
        EuclideanSpace.InGeneralPosition f ∧ c = tverbergCount f r} := rfl

/-- The **maximum conic Tverberg partition count** $P(d, r)$ in `ℝ^d`. -/
noncomputable def conicTverbergMaxCount (d r : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ f : Fin (d * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
    IsLinearGeneralPosition f ∧ c = conicTverbergCount f r}

/-- Definitional unfolding of `Convex.conicTverbergMaxCount`. -/
theorem conicTverbergMaxCount_def (d r : ℕ) :
    conicTverbergMaxCount d r =
      sSup {c : ℕ | ∃ f : Fin (d * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
        IsLinearGeneralPosition f ∧ c = conicTverbergCount f r} := rfl

/-- Boundedness above of the counts defining `Convex.tverbergMaxCount d r`. -/
theorem bddAbove_tverbergCount_inGeneralPosition (d r : ℕ) :
    BddAbove {c : ℕ | ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
      EuclideanSpace.InGeneralPosition f ∧ c = tverbergCount f r} :=
  ⟨Fintype.card (Finpartition (Finset.univ : Finset (Fin ((d + 1) * (r - 1) + 1)))),
    by rintro _ ⟨f, -, rfl⟩; exact tverbergCount_le_card_finpartition f r⟩

/-- Boundedness above of the counts defining `Convex.conicTverbergMaxCount d r`. -/
theorem bddAbove_conicTverbergCount_isLinearGeneralPosition (d r : ℕ) :
    BddAbove {c : ℕ | ∃ f : Fin (d * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
      IsLinearGeneralPosition f ∧ c = conicTverbergCount f r} :=
  ⟨Fintype.card (Finpartition (Finset.univ : Finset (Fin (d * (r - 1) + 1)))),
    by rintro _ ⟨f, -, rfl⟩; exact conicTverbergCount_le_card_finpartition f r⟩

/-- **Attainment of `Convex.tverbergMinCount`**. -/
theorem exists_tverbergCount_eq_tverbergMinCount (d r : ℕ) :
    ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
      tverbergCount f r = tverbergMinCount d r := by
  obtain ⟨f, hf⟩ := Nat.sInf_mem (s := {c : ℕ |
    ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d), c = tverbergCount f r})
    ⟨tverbergCount 0 r, 0, rfl⟩
  exact ⟨f, hf.symm⟩

/-- Lower-bound property of `Convex.tverbergMinCount d r`. -/
theorem tverbergMinCount_le_tverbergCount {d r : ℕ}
    (f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d)) :
    tverbergMinCount d r ≤ tverbergCount f r := Nat.sInf_le ⟨f, rfl⟩

/-- **Attainment of `Convex.tverbergMaxCount`** in general position. -/
theorem exists_inGeneralPosition_tverbergCount_eq_tverbergMaxCount (d r : ℕ) :
    ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
      EuclideanSpace.InGeneralPosition f ∧ tverbergCount f r = tverbergMaxCount d r := by
  let f₀ : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ EuclideanSpace.momentCurve d i.val
  have hf₀ : EuclideanSpace.InGeneralPosition f₀ :=
    EuclideanSpace.inGeneralPosition_momentCurve (Nat.cast_injective.comp Fin.val_injective)
  obtain ⟨f, hf_gp, hf_eq⟩ := Nat.sSup_mem (s := {c : ℕ |
    ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
      EuclideanSpace.InGeneralPosition f ∧ c = tverbergCount f r})
    ⟨tverbergCount f₀ r, f₀, hf₀, rfl⟩ (bddAbove_tverbergCount_inGeneralPosition d r)
  exact ⟨f, hf_gp, hf_eq.symm⟩

/-- Upper-bound property of `Convex.tverbergMaxCount d r` in general position. -/
theorem tverbergCount_le_tverbergMaxCount {d r : ℕ}
    {f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d)}
    (hf : EuclideanSpace.InGeneralPosition f) :
    tverbergCount f r ≤ tverbergMaxCount d r :=
  le_csSup (bddAbove_tverbergCount_inGeneralPosition d r) ⟨f, hf, rfl⟩

/-- `tverbergMinCount d r ≤ tverbergMaxCount d r` for all `d, r : ℕ`. -/
theorem tverbergMinCount_le_tverbergMaxCount (d r : ℕ) :
    tverbergMinCount d r ≤ tverbergMaxCount d r := by
  obtain ⟨f, -, hfeq⟩ := exists_inGeneralPosition_tverbergCount_eq_tverbergMaxCount d r
  exact hfeq ▸ tverbergMinCount_le_tverbergCount f

/-- **Attainment of `Convex.conicTverbergMaxCount`** in linear general position. -/
theorem exists_isLinearGeneralPosition_conicTverbergCount_eq_conicTverbergMaxCount (d r : ℕ) :
    ∃ f : Fin (d * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
      IsLinearGeneralPosition f ∧ conicTverbergCount f r = conicTverbergMaxCount d r := by
  obtain ⟨f₀, hf₀⟩ := exists_isLinearGeneralPosition d (d * (r - 1) + 1)
  obtain ⟨f, hf_lgp, hf_eq⟩ := Nat.sSup_mem (s := {c : ℕ |
    ∃ f : Fin (d * (r - 1) + 1) → EuclideanSpace ℝ (Fin d),
      IsLinearGeneralPosition f ∧ c = conicTverbergCount f r})
    ⟨conicTverbergCount f₀ r, f₀, hf₀, rfl⟩
    (bddAbove_conicTverbergCount_isLinearGeneralPosition d r)
  exact ⟨f, hf_lgp, hf_eq.symm⟩

/-- Upper-bound property of `Convex.conicTverbergMaxCount d r` in linear general position. -/
theorem conicTverbergCount_le_conicTverbergMaxCount {d r : ℕ}
    {f : Fin (d * (r - 1) + 1) → EuclideanSpace ℝ (Fin d)} (hf : IsLinearGeneralPosition f) :
    conicTverbergCount f r ≤ conicTverbergMaxCount d r :=
  le_csSup (bddAbove_conicTverbergCount_isLinearGeneralPosition d r) ⟨f, hf, rfl⟩

/-- For `r ≥ 1`, `1 ≤ tverbergMinCount d r`. -/
theorem one_le_tverbergMinCount (d : ℕ) {r : ℕ} (hr : 1 ≤ r) : 1 ≤ tverbergMinCount d r := by
  obtain ⟨f, hf⟩ := exists_tverbergCount_eq_tverbergMinCount d r
  rw [← hf]
  have hcard : (r - 1) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) + 1 ≤
      Fintype.card (Fin ((d + 1) * (r - 1) + 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin, Nat.mul_comm]
  exact tverbergCount_pos hr hcard f

/-- By Radon partition uniqueness, `tverbergMaxCount d 2 = 1` for every `d : ℕ`. -/
@[simp]
theorem tverbergMaxCount_two (d : ℕ) : tverbergMaxCount d 2 = 1 := by
  obtain ⟨f, hf_gp, hfeq⟩ := exists_inGeneralPosition_tverbergCount_eq_tverbergMaxCount d 2
  let e : Fin (d + 2) ≃ Fin ((d + 1) * (2 - 1) + 1) := finCongr (by omega)
  rw [← hfeq, ← tverbergCount_comp_equiv e f 2]
  exact tverbergCount_two_of_inGeneralPosition (hf_gp.comp_injective e.injective)

/-- Extension monotonicity: every `f : ι → E` with
`(Module.finrank ℝ E + 1) * (r - 1) + 1 ≤ Fintype.card ι` satisfies
`tverbergMinCount (Module.finrank ℝ E) r ≤ tverbergCount f r`. -/
theorem tverbergMinCount_le_tverbergCount_of_card_ge {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hcard : (Module.finrank ℝ E + 1) * (r - 1) + 1 ≤ Fintype.card ι) (f : ι → E) :
    tverbergMinCount (Module.finrank ℝ E) r ≤ tverbergCount f r := by
  set d := Module.finrank ℝ E
  let N := (d + 1) * (r - 1) + 1
  obtain ⟨J, -, hJcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := N)
    (by simpa [N] using hcard)
  obtain ⟨j₀, hj₀J⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
  let eJ : Fin N ≃ J := (Fintype.equivFinOfCardEq (by simp [hJcard])).symm
  let eE : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ E).equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  have hmin : tverbergMinCount d r ≤ tverbergCount (fun x : J ↦ f x.1) r :=
    (tverbergMinCount_le_tverbergCount fun k ↦ eE (f (eJ k).1)).trans
      ((tverbergCount_comp_equiv eJ (fun x : J ↦ eE (f x.1)) r).trans
        (tverbergCount_affineEquiv_comp eE.toAffineEquiv (fun x : J ↦ f x.1) r)).le
  refine hmin.trans ?_
  let embJ : J ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let extPart : Finset J → Finset ι := fun A ↦
    if ⟨j₀, hj₀J⟩ ∈ A then A.map embJ ∪ Jᶜ else A.map embJ
  have hinter_ext : ∀ A : Finset J, extPart A ∩ J = A.map embJ := fun A ↦ by
    dsimp only [extPart]; split_ifs
    · ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map, Finset.mem_compl]
      exact ⟨fun ⟨h1, hiJ⟩ ↦ h1.elim id (fun hiJc ↦ absurd hiJ hiJc),
        fun ⟨y, hyA, hyi⟩ ↦ ⟨Or.inl ⟨y, hyA, hyi⟩, hyi ▸ y.2⟩⟩
    · ext i; simp only [Finset.mem_inter, Finset.mem_map]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨y, hyA, hyi⟩ ↦ ⟨⟨y, hyA, hyi⟩, hyi ▸ y.2⟩⟩
  have hext_inj : Function.Injective extPart := fun A B hAB ↦ by
    have h := congrArg (· ∩ J) hAB; rw [hinter_ext A, hinter_ext B] at h
    ext x; simpa [embJ] using Finset.ext_iff.mp h x.1
  have hsub_ext : ∀ A : Finset J, A.map embJ ⊆ extPart A := fun A ↦
    hinter_ext A ▸ Finset.inter_subset_left
  let lift : {P : Finpartition (Finset.univ : Finset J) //
      IsTverbergPartition (fun x : J ↦ f x.1) r P} →
      {Q : Finpartition (Finset.univ : Finset ι) // IsTverbergPartition f r Q} := fun ⟨P, hP⟩ ↦ by
    let parts : Finset (Finset ι) := P.parts.image extPart
    have hunique : ∀ i ∈ (Finset.univ : Finset ι), ∃! t, t ∈ parts ∧ i ∈ t := fun i _ ↦ by
      by_cases hiJ : i ∈ J
      · obtain ⟨A, ⟨hA_mem, hiA⟩, hA_uniq⟩ := P.existsUnique_mem (Finset.mem_univ ⟨i, hiJ⟩)
        refine ⟨extPart A, ⟨Finset.mem_image_of_mem _ hA_mem,
          hsub_ext A (Finset.mem_map.mpr ⟨⟨i, hiJ⟩, hiA, rfl⟩)⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨y, hyB, hyi⟩ := Finset.mem_map.mp (hinter_ext B ▸ Finset.mem_inter.mpr ⟨hit, hiJ⟩)
        have hy_eq : y = ⟨i, hiJ⟩ := Subtype.ext hyi
        exact congrArg extPart (hA_uniq B ⟨hB, hy_eq ▸ hyB⟩)
      · obtain ⟨A₀, ⟨hA₀_mem, hj₀A₀⟩, hA₀_uniq⟩ := P.existsUnique_mem (Finset.mem_univ ⟨j₀, hj₀J⟩)
        refine ⟨extPart A₀, ⟨Finset.mem_image_of_mem _ hA₀_mem, by simp [extPart, hj₀A₀, hiJ]⟩,
          fun t ⟨ht, hit⟩ ↦ ?_⟩
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
        have hj₀B : ⟨j₀, hj₀J⟩ ∈ B := by
          by_contra hnot; simp only [extPart, hnot, ↓reduceIte, Finset.mem_map] at hit
          obtain ⟨⟨x, hxJ⟩, -, rfl⟩ := hit; exact hiJ hxJ
        exact congrArg extPart (hA₀_uniq B ⟨hB, hj₀B⟩)
    have hempty : ∅ ∉ parts := fun h ↦ by
      obtain ⟨A, hA, h_emp⟩ := Finset.mem_image.mp h
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hA
      exact Finset.notMem_empty x.1 (h_emp ▸ hsub_ext A (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
    refine ⟨Finpartition.ofExistsUnique parts (fun p _ ↦ Finset.subset_univ p) hunique hempty,
      by change (P.parts.image extPart).card = r
         rw [Finset.card_image_of_injective _ hext_inj, hP.1], ?_⟩
    obtain ⟨y, hy⟩ := hP.2
    refine ⟨y, Set.mem_iInter₂.mpr fun B hB ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    refine convexHull_mono ?_ (Set.mem_iInter₂.mp hy A hA)
    rintro _ ⟨x, hxA, rfl⟩
    exact ⟨x.1, hsub_ext A (Finset.mem_map.mpr ⟨x, hxA, rfl⟩), rfl⟩
  refine Nat.card_le_card_of_injective lift fun ⟨P₁, _⟩ ⟨P₂, _⟩ heq ↦ ?_
  have hparts : P₁.parts.image extPart = P₂.parts.image extPart :=
    congrArg (fun x ↦ x.1.parts) heq
  refine Subtype.ext (Finpartition.ext ?_); ext A
  have hmem := Finset.ext_iff.mp hparts (extPart A)
  have hinj_mem : ∀ S : Finset (Finset J), extPart A ∈ S.image extPart ↔ A ∈ S := fun S ↦
    ⟨fun h ↦ by obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp h; exact hext_inj hBA ▸ hB,
     fun h ↦ Finset.mem_image_of_mem _ h⟩
  rwa [hinj_mem, hinj_mem] at hmem

/-! ### Sierksma's conjecture, proved base cases, and sharpness at `r = 0` -/

/-- **Sierksma's conjecture at `(d, r)`**: `tverbergMinCount d r = ((r - 1)!) ^ d`. -/
def SierksmaConjectureAt (d r : ℕ) : Prop :=
  tverbergMinCount d r = (Nat.factorial (r - 1)) ^ d

/-- Definitional unfolding of `Convex.SierksmaConjectureAt`. -/
theorem sierksmaConjectureAt_def (d r : ℕ) :
    SierksmaConjectureAt d r = (tverbergMinCount d r = (Nat.factorial (r - 1)) ^ d) := rfl

@[simp, grind =]
theorem sierksmaConjectureAt_iff {d r : ℕ} :
    SierksmaConjectureAt d r ↔ tverbergMinCount d r = (Nat.factorial (r - 1)) ^ d := Iff.rfl

/-- **Sierksma's Dutch cheese conjecture** (1979): `∀ d r : ℕ, 1 ≤ r → SierksmaConjectureAt d r`. -/
def SierksmaConjecture : Prop := ∀ d r : ℕ, 1 ≤ r → SierksmaConjectureAt d r

/-- Definitional unfolding of `Convex.SierksmaConjecture`. -/
theorem sierksmaConjecture_def :
    SierksmaConjecture = ∀ d r : ℕ, 1 ≤ r → SierksmaConjectureAt d r := rfl

@[simp, grind =]
theorem sierksmaConjecture_iff :
    SierksmaConjecture ↔ ∀ d r : ℕ, 1 ≤ r → SierksmaConjectureAt d r := Iff.rfl

/-- **Base case `d = 0` of Sierksma's conjecture** (`r ≥ 1`). -/
theorem sierksmaConjectureAt_zero_left (r : ℕ) (hr : 1 ≤ r) : SierksmaConjectureAt 0 r := by
  classical
  rw [sierksmaConjectureAt_iff, pow_zero]
  refine le_antisymm ((tverbergMinCount_le_tverbergCount 0).trans ?_) (one_le_tverbergMinCount 0 hr)
  rw [tverbergCount, Nat.card_eq_fintype_card]
  suffices huniq : ∀ P : Finpartition (Finset.univ : Finset (Fin ((0 + 1) * (r - 1) + 1))),
      IsTverbergPartition (0 : Fin ((0 + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin 0)) r P →
      P = ⊥ by
    exact Fintype.card_le_one_iff_subsingleton.mpr ⟨fun ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ ↦
      Subtype.ext ((huniq P₁ hP₁).trans (huniq P₂ hP₂).symm)⟩
  intro P ⟨hcard, _⟩
  have hsum : ∑ A ∈ P.parts, A.card = r := by
    have hs := P.sum_card_parts; rw [Finset.card_univ, Fintype.card_fin] at hs; omega
  have hall_one : ∀ A ∈ P.parts, A.card = 1 := fun A hA ↦ by
    by_contra hne
    have hgt : 1 < A.card :=
      lt_of_le_of_ne (Finset.one_le_card.mpr (P.nonempty_of_mem_parts hA)) (Ne.symm hne)
    have hlt : P.parts.card < ∑ B ∈ P.parts, B.card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_lt_sum (fun B hB ↦ Finset.one_le_card.mpr (P.nonempty_of_mem_parts hB))
        ⟨A, hA, hgt⟩
    omega
  ext A; rw [Finpartition.mem_bot_iff]
  refine ⟨fun hA ↦ let ⟨x, hx⟩ := Finset.card_eq_one.mp (hall_one A hA)
    ⟨x, Finset.mem_univ x, hx.symm⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  obtain ⟨B, hB, hxB⟩ := P.exists_mem hx
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (hall_one B hB)
  rwa [Finset.mem_singleton.mp hxB]

/-- **Base case `r = 1` of Sierksma's conjecture**. -/
theorem sierksmaConjectureAt_one_right (d : ℕ) : SierksmaConjectureAt d 1 := by
  classical
  rw [sierksmaConjectureAt_iff]; simp only [Nat.sub_self, Nat.factorial_zero, one_pow]
  refine le_antisymm ((tverbergMinCount_le_tverbergCount 0).trans ?_)
    (one_le_tverbergMinCount d le_rfl)
  rw [tverbergCount, Nat.card_eq_fintype_card]
  refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ ↦ Subtype.ext ?_⟩
  have h1 : ∀ P : Finpartition (Finset.univ : Finset (Fin ((d + 1) * (1 - 1) + 1))),
      P.parts.card = 1 → P.parts = {Finset.univ} := fun P hcard ↦ by
    obtain ⟨A, hA⟩ := Finset.card_eq_one.mp hcard
    have hsup := P.sup_parts; rw [hA, Finset.sup_singleton, id_eq] at hsup; exact hsup ▸ hA
  exact Finpartition.ext ((h1 P₁ hP₁.1).trans (h1 P₂ hP₂.1).symm)

/-- **Base case `r = 2` of Sierksma's conjecture** (Radon case). -/
theorem sierksmaConjectureAt_two_right (d : ℕ) : SierksmaConjectureAt d 2 := by
  rw [sierksmaConjectureAt_iff]
  have hrhs : (Nat.factorial (2 - 1)) ^ d = 1 := by norm_num
  rw [hrhs]
  exact le_antisymm
    ((tverbergMinCount_le_tverbergMaxCount d 2).trans (tverbergMaxCount_two d).le)
    (one_le_tverbergMinCount d (by norm_num))

/-- **Boundary sharpness at `r = 0`**: `¬ SierksmaConjectureAt d 0` for every `d : ℕ`. -/
theorem not_sierksmaConjectureAt_zero_right (d : ℕ) : ¬ SierksmaConjectureAt d 0 := by
  rw [sierksmaConjectureAt_iff]; simp only [Nat.zero_sub, Nat.factorial_zero, one_pow]
  have h0 : tverbergMinCount d 0 ≤ tverbergCount 0 0 := tverbergMinCount_le_tverbergCount 0
  have he : IsEmpty {P : Finpartition (Finset.univ : Finset (Fin ((d + 1) * (0 - 1) + 1))) //
      IsTverbergPartition (0 : Fin ((d + 1) * (0 - 1) + 1) → EuclideanSpace ℝ (Fin d)) 0 P} :=
    ⟨fun ⟨P, hP⟩ ↦
      (P.parts_nonempty Finset.univ_nonempty.ne_empty).ne_empty (Finset.card_eq_zero.mp hP.1)⟩
  have hcount : tverbergCount (0 : Fin ((d + 1) * (0 - 1) + 1) → EuclideanSpace ℝ (Fin d)) 0 = 0 :=
    Nat.card_eq_zero.mpr (Or.inl he)
  omega

/-- Conditional universal lower bound under `Convex.SierksmaConjecture`. -/
theorem SierksmaConjecture.factorial_pow_le_tverbergCount (h : SierksmaConjecture)
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 1 ≤ r)
    (hcard : (Module.finrank ℝ E + 1) * (r - 1) + 1 ≤ Fintype.card ι) (f : ι → E) :
    (Nat.factorial (r - 1)) ^ (Module.finrank ℝ E) ≤ tverbergCount f r := by
  rw [← sierksmaConjectureAt_iff.mp (h (Module.finrank ℝ E) r hr)]
  exact tverbergMinCount_le_tverbergCount_of_card_ge hcard f

/-! ### Roudneff's open-half-space equivalence and conic-to-affine projection -/

/-- **Roudneff's open-half-space equivalence**: if `φ ≠ 0` and `0 < φ (f i)` for all `i : ι`, then
`IsConicTverbergPartition f r P ↔ IsTverbergPartition (fun i ↦ (φ (f i))⁻¹ • f i) r P`. -/
theorem isConicTverbergPartition_openHalfSpace_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [DecidableEq ι] {φ : E →ₗ[ℝ] ℝ} (hφ0 : φ ≠ 0) {f : ι → E}
    (hφ : ∀ i : ι, 0 < φ (f i)) {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)} :
    IsConicTverbergPartition f r P ↔ IsTverbergPartition (fun i ↦ (φ (f i))⁻¹ • f i) r P := by
  set g : ι → E := fun i ↦ (φ (f i))⁻¹ • f i
  have hφg : ∀ i : ι, φ (g i) = 1 := fun i ↦ by simp [g, inv_mul_cancel₀ (hφ i).ne']
  simp only [isConicTverbergPartition_iff, isTverbergPartition_iff]
  refine and_congr_right fun _ ↦ ?_
  rcases P.parts.eq_empty_or_nonempty with hemp | ⟨A₀, hA₀⟩
  · obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hφ0
    simp only [hemp, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      Set.iInter_false, Set.iInter_univ, Set.univ_nonempty, iff_true]
    exact ⟨v₀, fun h ↦ hv₀ (by simp [h])⟩
  · constructor
    · rintro ⟨x, hx0, hx⟩
      obtain ⟨c₀, hc₀_nn, hx_eq₀⟩ := (mem_posConeSpan_image_finset_iff f A₀ x).mp (hx A₀ hA₀)
      have hφx_pos : 0 < φ x := by
        have hex_pos : ∃ a : A₀, 0 < c₀ a := by
          by_contra! hall; apply hx0; rw [hx_eq₀]
          exact Finset.sum_eq_zero fun a _ ↦ by rw [le_antisymm (hall a) (hc₀_nn a), zero_smul]
        obtain ⟨a₀, ha₀_pos⟩ := hex_pos
        rw [hx_eq₀, map_sum]; simp_rw [map_smul, smul_eq_mul]
        exact lt_of_lt_of_le (mul_pos ha₀_pos (hφ a₀.1))
          (Finset.single_le_sum (fun a _ ↦ mul_nonneg (hc₀_nn a) (hφ a.1).le)
            (Finset.mem_univ a₀))
      refine ⟨(φ x)⁻¹ • x, Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩
      obtain ⟨c, hc_nn, hx_eq⟩ := (mem_posConeSpan_image_finset_iff f A x).mp (hx A hA)
      rw [mem_convexHull_image_finset_iff]
      refine ⟨fun a ↦ (φ x)⁻¹ * c a * φ (f a.1),
        fun a ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hφx_pos.le) (hc_nn a)) (hφ a.1).le, ?_, ?_⟩
      · have hsum_φ : ∑ a : A, c a * φ (f a.1) = φ x := by
          simpa [map_sum, map_smul, smul_eq_mul] using (congrArg φ hx_eq).symm
        calc ∑ a : A, (φ x)⁻¹ * c a * φ (f a.1)
            = (φ x)⁻¹ * ∑ a : A, c a * φ (f a.1) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 1 := by rw [hsum_φ, inv_mul_cancel₀ hφx_pos.ne']
      · calc ∑ a : A, ((φ x)⁻¹ * c a * φ (f a.1)) • g a.1
            = (φ x)⁻¹ • ∑ a : A, c a • f a.1 := by
                rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
                dsimp only [g]; rw [smul_smul, smul_smul,
                  mul_assoc ((φ x)⁻¹ * c a) (φ (f a.1)) (φ (f a.1))⁻¹,
                  mul_inv_cancel₀ (hφ a.1).ne', mul_one]
          _ = (φ x)⁻¹ • x := by rw [← hx_eq]
    · rintro ⟨y, hy⟩
      obtain ⟨w₀, -, hw₀1, hw₀y⟩ :=
        (mem_convexHull_image_finset_iff g A₀ y).mp (Set.mem_iInter₂.mp hy A₀ hA₀)
      have hy_ne : y ≠ 0 := fun hy0 ↦ by
        have hφy : φ y = 1 := by
          rw [← hw₀y, map_sum]; simp_rw [map_smul, hφg, smul_eq_mul, mul_one]; exact hw₀1
        rw [hy0, map_zero] at hφy; exact (zero_ne_one' ℝ) hφy
      refine ⟨y, hy_ne, fun A hA ↦ ?_⟩
      obtain ⟨w, hw0, -, hwy⟩ :=
        (mem_convexHull_image_finset_iff g A y).mp (Set.mem_iInter₂.mp hy A hA)
      rw [mem_posConeSpan_image_finset_iff]
      refine ⟨fun a ↦ w a * (φ (f a.1))⁻¹,
        fun a ↦ mul_nonneg (hw0 a) (inv_nonneg.mpr (hφ a.1).le), ?_⟩
      rw [← hwy]; exact Finset.sum_congr rfl fun a _ ↦ (mul_smul (w a) (φ (f a.1))⁻¹ (f a.1)).symm

/-- Equality of conic and radially projected affine Tverberg counts in `{x | 0 < φ x}`. -/
theorem conicTverbergCount_eq_tverbergCount_of_pos_linearMap {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι] {φ : E →ₗ[ℝ] ℝ} (hφ0 : φ ≠ 0)
    {f : ι → E} (hφ : ∀ i : ι, 0 < φ (f i)) (r : ℕ) :
    conicTverbergCount f r = tverbergCount (fun i ↦ (φ (f i))⁻¹ • f i) r :=
  Nat.card_congr
    ((Equiv.refl _).subtypeEquiv fun _ ↦ isConicTverbergPartition_openHalfSpace_iff hφ0 hφ)

private lemma isTverbergPartition_comp_injective_affineMap_iff {E F ι : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {α : F →ᵃ[ℝ] E} (hα : Function.Injective α)
    {p : ι → F} {r : ℕ} {P : Finpartition (Finset.univ : Finset ι)} :
    IsTverbergPartition (α ∘ p) r P ↔ IsTverbergPartition p r P := by
  simp only [isTverbergPartition_iff]
  obtain ⟨A₀, hA₀⟩ := P.parts_nonempty Finset.univ_nonempty.ne_empty
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hyA₀ := Set.mem_iInter₂.mp hy A₀ hA₀
    rw [Set.image_comp, ← AffineMap.image_convexHull α] at hyA₀
    obtain ⟨z, -, rfl⟩ := hyA₀
    refine ⟨z, Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩
    have hyA := Set.mem_iInter₂.mp hy A hA
    rw [Set.image_comp, ← AffineMap.image_convexHull α] at hyA
    obtain ⟨z', hz', heq⟩ := hyA; exact hα heq ▸ hz'
  · refine ⟨α x, Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩
    rw [Set.image_comp, ← AffineMap.image_convexHull α]
    exact ⟨x, Set.mem_iInter₂.mp hx A hA, rfl⟩

private lemma finrank_ker_add_one_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {φ : E →ₗ[ℝ] ℝ} (hφ0 : φ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker φ) + 1 = Module.finrank ℝ E := by
  obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hφ0
  have hsurj : Function.Surjective φ := fun t ↦
    ⟨(t * (φ v₀)⁻¹) • v₀, by simp [mul_assoc, inv_mul_cancel₀ (by simpa using hv₀)]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn; omega

/-- **Open-half-space conic Tverberg theorem**: if `φ ≠ 0`, `0 < φ (f i)` for all `i : ι`,
`1 ≤ r`, and `(Module.finrank ℝ E) * (r - 1) + 1 ≤ Fintype.card ι`, then `f` admits an unordered
conic Tverberg `r`-partition. -/
theorem exists_isConicTverbergPartition_of_pos_linearMap {E ι : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] {φ : E →ₗ[ℝ] ℝ}
    (hφ0 : φ ≠ 0) {f : ι → E} (hφ : ∀ i : ι, 0 < φ (f i)) {r : ℕ} (hr : 1 ≤ r)
    (hcard : Module.finrank ℝ E * (r - 1) + 1 ≤ Fintype.card ι) :
    ∃ P : Finpartition (Finset.univ : Finset ι), IsConicTverbergPartition f r P := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set g : ι → E := fun i ↦ (φ (f i))⁻¹ • f i
  have hφg : ∀ i : ι, φ (g i) = 1 := fun i ↦ by simp [g, inv_mul_cancel₀ (hφ i).ne']
  let u₀ : E := g i₀
  let H := LinearMap.ker φ
  let p : ι → H := fun i ↦ ⟨g i - u₀, by simp [H, u₀, hφg]⟩
  have hcard_H : (r - 1) * (Module.finrank ℝ H + 1) + 1 ≤ Fintype.card ι := by
    rw [finrank_ker_add_one_of_ne_zero hφ0, Nat.mul_comm]; exact hcard
  obtain ⟨P, hP⟩ := exists_isTverbergPartition hr hcard_H p
  let ιH : H →ᵃ[ℝ] E := H.subtype.toAffineMap +ᵥ AffineMap.const ℝ H u₀
  have hιH_apply : ∀ z : H, ιH z = (z : E) + u₀ := fun z ↦ by simp [ιH, vadd_eq_add]
  have hιH_inj : Function.Injective ιH := fun z₁ z₂ heq ↦ by
    rw [hιH_apply, hιH_apply, add_left_inj] at heq; exact Subtype.ext heq
  have hcomp : ιH ∘ p = g := by ext i; simp [hιH_apply, p]
  have hPg : IsTverbergPartition g r P := by
    rw [← hcomp]; exact (isTverbergPartition_comp_injective_affineMap_iff hιH_inj).mpr hP
  exact ⟨P, (isConicTverbergPartition_openHalfSpace_iff hφ0 hφ).mpr hPg⟩

/-- Positivity of `Convex.conicTverbergCount` in `{x | 0 < φ x}` above the conic Tverberg
threshold. -/
theorem conicTverbergCount_pos_of_pos_linearMap {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] {φ : E →ₗ[ℝ] ℝ} (hφ0 : φ ≠ 0)
    {f : ι → E} (hφ : ∀ i : ι, 0 < φ (f i)) {r : ℕ} (hr : 1 ≤ r)
    (hcard : Module.finrank ℝ E * (r - 1) + 1 ≤ Fintype.card ι) :
    0 < conicTverbergCount f r := by
  obtain ⟨P, hP⟩ := exists_isConicTverbergPartition_of_pos_linearMap hφ0 hφ hr hcard
  have : Nonempty {P : Finpartition (Finset.univ : Finset ι) // IsConicTverbergPartition f r P} :=
    ⟨⟨P, hP⟩⟩
  exact Nat.card_pos

/-- **Conic-to-affine projection bound**: if `f : Fin ((d + 1) * (r - 1) + 1) → ℝ^{d + 1}` is in
linear general position and `0 ∉ convexHull ℝ (Set.range f)`, then
`conicTverbergCount f r ≤ tverbergMaxCount d r`. -/
theorem conicTverbergCount_le_tverbergMaxCount_of_origin_notMem_convexHull {d r : ℕ}
    {f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin (d + 1))}
    (hf : IsLinearGeneralPosition f)
    (h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∉ convexHull ℝ (Set.range f)) :
    conicTverbergCount f r ≤ tverbergMaxCount d r := by
  let N := (d + 1) * (r - 1) + 1
  obtain ⟨ψ, u, h0u, huK⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (Set.range f))
    ((Set.finite_range f).isCompact_convexHull ℝ).isClosed h0
  rw [map_zero] at h0u
  let φ : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ := ψ.toLinearMap
  have hφ : ∀ i : Fin N, 0 < φ (f i) := fun i ↦
    h0u.trans (huK (f i) (subset_convexHull ℝ _ (Set.mem_range_self i)))
  have hφ0 : φ ≠ 0 := fun h ↦ (hφ ⟨0, by omega⟩).ne' (by simp [h])
  rw [conicTverbergCount_eq_tverbergCount_of_pos_linearMap hφ0 hφ r]
  set g : Fin N → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ (φ (f i))⁻¹ • f i
  have hφg : ∀ i : Fin N, φ (g i) = 1 := fun i ↦ by simp [g, inv_mul_cancel₀ (hφ i).ne']
  let u₀ : EuclideanSpace ℝ (Fin (d + 1)) := g ⟨0, by omega⟩
  let H := LinearMap.ker φ
  have hfinH : Module.finrank ℝ H = d := by
    have h1 := finrank_ker_add_one_of_ne_zero hφ0
    rw [finrank_euclideanSpace_fin] at h1; exact Nat.succ.inj h1
  let eH : H ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasisOfFinrankEq ℝ H hfinH).equivFun.trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  let p : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ eH ⟨g i - u₀, by simp [H, u₀, hφg]⟩
  let ιH : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (H.subtype.comp eH.symm.toLinearMap).toAffineMap +ᵥ
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) u₀
  have hιH_apply : ∀ z : EuclideanSpace ℝ (Fin d), ιH z = (eH.symm z : H) + u₀ := fun z ↦ by
    simp [ιH, vadd_eq_add]
  have hιH_inj : Function.Injective ιH := fun z₁ z₂ heq ↦ by
    rw [hιH_apply, hιH_apply, add_left_inj] at heq; exact eH.symm.injective (Subtype.ext heq)
  have hcomp : ιH ∘ p = g := by ext i; simp [hιH_apply, p]
  have hcount_eq : tverbergCount g r = tverbergCount p r := by
    rw [← hcomp]
    exact Nat.card_congr ((Equiv.refl _).subtypeEquiv
      fun _ ↦ isTverbergPartition_comp_injective_affineMap_iff hιH_inj)
  have hp_gp : EuclideanSpace.InGeneralPosition p := by
    intro s hs; rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_vsub
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum 0] at hw_vsub
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hw_vsub
    have hsum_H : ∑ j : s, w j • (eH.symm (p j.1) : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
      have h0_sub : (eH.symm (∑ j : s, w j • p j.1) : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
        rw [hw_vsub, map_zero, Submodule.coe_zero]
      simpa [map_sum, map_smul] using h0_sub
    have hsum_g : ∑ j : s, w j • g j.1 = 0 := by
      have hrew : ∀ j : s, (eH.symm (p j.1) : EuclideanSpace ℝ (Fin (d + 1))) = g j.1 - u₀ :=
        fun j ↦ by simp [p]
      simp_rw [hrew, smul_sub] at hsum_H
      rwa [Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, zero_smul, sub_zero] at hsum_H
    have hs_fin : s.card ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [finrank_euclideanSpace_fin]; exact hs
    have hlin := Fintype.linearIndependent_iff.mp (hf s hs_fin)
    have hsum_f : ∑ j : s, (w j * (φ (f j.1))⁻¹) • f j.1 = 0 := by simpa [g, mul_smul] using hsum_g
    intro j
    exact (mul_eq_zero.mp (hlin (fun k : s ↦ w k * (φ (f k.1))⁻¹) hsum_f j)).resolve_right
      (inv_ne_zero (hφ j.1).ne')
  rw [hcount_eq]; exact tverbergCount_le_tverbergMaxCount hp_gp

/-- **Joint intended-domain non-vacuity witness**: for every `d : ℕ` and `r ≥ 1`, there exists
`f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin (d + 1))` satisfying
`IsLinearGeneralPosition f`, `0 ∉ convexHull ℝ (Set.range f)`, and `0 < conicTverbergCount f r`. -/
theorem exists_isLinearGeneralPosition_origin_notMem_and_conicTverbergCount_pos (d : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ f : Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin (d + 1)),
      IsLinearGeneralPosition f ∧
        (0 : EuclideanSpace ℝ (Fin (d + 1))) ∉ convexHull ℝ (Set.range f) ∧
        0 < conicTverbergCount f r := by
  let N := (d + 1) * (r - 1) + 1
  let f := vandermondeLinearConfig (d + 1) N
  let φ : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (0 : Fin (d + 1))).comp
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toLinearMap
  have hφf : ∀ i : Fin N, φ (f i) = 1 := fun i ↦ by
    change (f i) 0 = 1; simp [f, vandermondeLinearConfig]
  have hφ_pos : ∀ i : Fin N, 0 < φ (f i) := fun i ↦ by rw [hφf i]; exact zero_lt_one
  have hφ0 : φ ≠ 0 := fun h ↦ (zero_ne_one' ℝ) (by simpa [h] using (hφf ⟨0, by omega⟩).symm)
  refine ⟨f, isLinearGeneralPosition_vandermondeLinearConfig (d + 1) N, fun h0 ↦ ?_, ?_⟩
  · have h1 : φ 0 = 1 := convexHull_min (by rintro _ ⟨i, rfl⟩; exact hφf i)
      ((convex_singleton (1 : ℝ)).linear_preimage φ) h0
    simp at h1
  · have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) * (r - 1) + 1 ≤
        Fintype.card (Fin N) := by rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    exact conicTverbergCount_pos_of_pos_linearMap hφ0 hφ_pos hr hcard

/-- For every `d ≥ 1` and `r ≥ 1`, `1 ≤ conicTverbergMaxCount d r`. -/
theorem one_le_conicTverbergMaxCount {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    1 ≤ conicTverbergMaxCount d r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨f, hf_lgp, -, hf_pos⟩ :=
    exists_isLinearGeneralPosition_origin_notMem_and_conicTverbergCount_pos k hr
  exact hf_pos.trans_le (conicTverbergCount_le_conicTverbergMaxCount hf_lgp)

end Convex
