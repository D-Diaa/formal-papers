/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.BasePolytope

import PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Edmonds' Matroid Partition Theorem and Base-Polytope Midpoints

This module establishes Edmonds' matroid partition theorem on finite matroids by reduction to
`k`-fold matroid unions (`Matroid.mulUnion` from `PaperLib.Combinatorics.Matroid.Intersection`),
derives the disjoint-bases partition characterization and fractional base-polytope midpoint
consequences, and records the non-partitionability of `U_{1,3}`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Matroid.exists_partition_indep_iff`: Edmonds' matroid partition theorem — a finite
  matroid `M` can be partitioned into `k` pairwise disjoint independent sets if and only if
  `T.ncard ≤ k * M.rk T` for every subset `T ⊆ M.E`.
* `PaperLib.Matroid.exists_iUnion_indep_iff`: covering variant without disjointness, equivalent to
  the partition criterion.
* `PaperLib.Matroid.exists_partition_isBase_of_rk_eq`,
  `PaperLib.Matroid.exists_partition_isBase_iff`: partition of a finite matroid into `k` pairwise
  disjoint bases under the rank-partition condition and `M.E.ncard = k * M.rank`.
* `PaperLib.Matroid.exists_partition_isBase_of_inv_nat_indicator_mem_basePolytope`: partition into
  `k` disjoint bases whenever the uniform `1 / k` indicator on `M.E` lies in `M.basePolytope`.
* `PaperLib.Matroid.even_ncard_and_exists_disjoint_isBase_of_half_indicator_mem_basePolytope`,
  `PaperLib.Matroid.half_indicator_mem_basePolytope_iff_exists_disjoint_isBase`,
  `PaperLib.Matroid.even_ncard_and_exists_disjoint_isBase_of_const_half_mem_basePolytope`,
  `PaperLib.Matroid.const_half_mem_basePolytope_iff_exists_disjoint_isBase`: two-base midpoint
  corollaries connecting `M.basePolytope` with even ground-set cardinality and complementary base
  pairs.
* `PaperLib.Matroid.unif_one_three_not_partitionable`: non-partitionability of `U_{1,3}` into two
  independent sets or two bases, and exclusion of the constant `1 / 2` vector from its base
  polytope.

## References

* J. Edmonds, *Minimum partition of a matroid into independent subsets*, J. Res. Natl. Bur. Stand.
  Sect. B **69B** (1965), 67–72.
* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 978-0-19-856694-6.

## Tags

matroid, matroid partition, matroid union, base polytope
-/

public section

open Set Function
open _root_.Matroid (unif unif_ground unif_isBase_iff unif_rk_eq mulUnion
  mulUnion_indep_iff mulUnion_indep_iff_pairwiseDisjoint exists_indep_iUnion_eq_ground_iff
  sum_subset_le_rk_of_mem_basePolytope basePolytope_linear_eq sum_indicator_eq_ncard_inter
  convex_basePolytope indicator_mem_basePolytope)

namespace PaperLib.Matroid

section PartitionTheorems

variable {α : Type*} {M : _root_.Matroid α}

/-- **Edmonds' Matroid Partition Theorem**: a finite matroid `M` can be partitioned into `k`
pairwise disjoint independent sets covering `M.E` if and only if `T.ncard ≤ k * M.rk T` holds for
every subset `T ⊆ M.E`. -/
theorem exists_partition_indep_iff [M.Finite] (k : ℕ) :
    (∃ I : Fin k → Set α,
      (∀ i, M.Indep (I i)) ∧ (⋃ i, I i) = M.E ∧ Pairwise (Disjoint on I)) ↔
      ∀ T ⊆ M.E, T.ncard ≤ k * M.rk T := by
  have hpart :
      (∃ I : Fin k → Set α,
        (∀ i, M.Indep (I i)) ∧ (⋃ i, I i) = M.E ∧ Pairwise (Disjoint on I)) ↔
        (M.mulUnion k).Indep M.E := by
    rw [mulUnion_indep_iff_pairwiseDisjoint]
    exact ⟨fun ⟨I, hI, hcov, hdisj⟩ ↦ ⟨I, hI, hdisj, hcov.symm⟩,
      fun ⟨I, hI, hdisj, hcov⟩ ↦ ⟨I, hI, hcov.symm, hdisj⟩⟩
  have hcov :
      (M.mulUnion k).Indep M.E ↔
        ∃ I : Fin k → Set α, (∀ i, M.Indep (I i)) ∧ (⋃ i, I i) = M.E := by
    rw [mulUnion_indep_iff]
    exact ⟨fun ⟨I, hI, hcov⟩ ↦ ⟨I, hI, hcov.symm⟩, fun ⟨I, hI, hcov⟩ ↦ ⟨I, hI, hcov.symm⟩⟩
  exact hpart.trans (hcov.trans (exists_indep_iUnion_eq_ground_iff M k))

/-- **Covering characterization for matroid partitioning**: a finite matroid `M` can be covered by
`k` (not necessarily disjoint) independent sets if and only if `T.ncard ≤ k * M.rk T` for every
`T ⊆ M.E`. -/
theorem exists_iUnion_indep_iff [M.Finite] (k : ℕ) :
    (∃ I : Fin k → Set α, (∀ i, M.Indep (I i)) ∧ (⋃ i, I i) = M.E) ↔
      ∀ T ⊆ M.E, T.ncard ≤ k * M.rk T :=
  exists_indep_iUnion_eq_ground_iff M k

/-- **Disjoint-bases partition theorem**: if a finite matroid `M` satisfies
`∀ T ⊆ M.E, T.ncard ≤ k * M.rk T` and `M.E.ncard = k * M.rank`, then `M.E` partitions into `k`
pairwise disjoint bases of `M`. -/
theorem exists_partition_isBase_of_rk_eq [M.Finite] {k : ℕ}
    (hbound : ∀ T ⊆ M.E, T.ncard ≤ k * M.rk T) (hcard : M.E.ncard = k * M.rank) :
    ∃ B : Fin k → Set α,
      (∀ i, M.IsBase (B i)) ∧ (⋃ i, B i) = M.E ∧ Pairwise (Disjoint on B) := by
  obtain ⟨I, hI, hcov, hdisj⟩ := (exists_partition_indep_iff k).mpr hbound
  have hsum_eq : ∑ i : Fin k, (I i).ncard = ∑ _ : Fin k, M.rank := by
    rw [← finsum_eq_sum_of_fintype,
      ← ncard_iUnion_of_finite (fun i ↦ (hI i).finite) hdisj, hcov, hcard,
      Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)), (I i).ncard ≤ M.rank := fun i _ ↦
    (hI i).rk_eq_ncard ▸ M.rk_le_rank (I i)
  have hcard_i : ∀ i : Fin k, (I i).ncard = M.rank := fun i ↦
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)
  refine ⟨I, fun i ↦ ?_, hcov, hdisj⟩
  obtain ⟨B, hB, hsub⟩ := (hI i).exists_isBase_superset
  exact (eq_of_subset_of_ncard_le hsub (by rw [hB.ncard_eq_rank, hcard_i i]) hB.finite) ▸ hB

/-- **Equivalence characterization for partitioning into bases**: a finite matroid `M` partitions
into `k` pairwise disjoint bases if and only if `T.ncard ≤ k * M.rk T` for all `T ⊆ M.E` and
`M.E.ncard = k * M.rank`. -/
theorem exists_partition_isBase_iff [M.Finite] (k : ℕ) :
    (∃ B : Fin k → Set α,
      (∀ i, M.IsBase (B i)) ∧ (⋃ i, B i) = M.E ∧ Pairwise (Disjoint on B)) ↔
      (∀ T ⊆ M.E, T.ncard ≤ k * M.rk T) ∧ M.E.ncard = k * M.rank := by
  constructor
  · rintro ⟨B, hB, hcov, hdisj⟩
    refine ⟨(exists_partition_indep_iff k).mp ⟨B, fun i ↦ (hB i).indep, hcov, hdisj⟩, ?_⟩
    rw [← hcov, ncard_iUnion_of_finite (fun i ↦ (hB i).finite) hdisj, finsum_eq_sum_of_fintype]
    calc ∑ i : Fin k, (B i).ncard = ∑ _ : Fin k, M.rank :=
          Finset.sum_congr rfl fun i _ ↦ (hB i).ncard_eq_rank
      _ = k * M.rank := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  · rintro ⟨hbound, hcard⟩
    exact exists_partition_isBase_of_rk_eq hbound hcard

end PartitionTheorems

section BasePolytopeCorollaries

variable {α : Type*} {M : _root_.Matroid α}

private def sumFinsetLM (S : Finset α) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ e ∈ S, y e
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' a y := by simp [Finset.mul_sum]

private lemma sum_toFinset_of_mem_basePolytope (M : _root_.Matroid α) [M.Finite]
    {x : α → ℝ} (hx : x ∈ M.basePolytope) {T : Set α} (hT : T ⊆ M.E) :
    ∑ e ∈ (M.ground_finite.subset hT).toFinset, x e ≤ (M.rk T : ℝ) := by
  have hTfin : T.Finite := M.ground_finite.subset hT
  have hcoe : (hTfin.toFinset : Set α) = T := hTfin.coe_toFinset
  conv_rhs => rw [← hcoe]
  exact sum_subset_le_rk_of_mem_basePolytope hTfin.toFinset hx

private lemma sum_ground_eq_rank_of_mem_basePolytope (M : _root_.Matroid α) [M.Finite]
    {x : α → ℝ} (hx : x ∈ M.basePolytope) :
    ∑ e ∈ M.ground_finite.toFinset, x e = (M.rank : ℝ) := by
  refine basePolytope_linear_eq (sumFinsetLM M.ground_finite.toFinset) (M.rank : ℝ) ?_ hx
  intro B hB
  change ∑ e ∈ M.ground_finite.toFinset, Set.indicator B (1 : α → ℝ) e = (M.rank : ℝ)
  rw [sum_indicator_eq_ncard_inter M.ground_finite.toFinset B, M.ground_finite.coe_toFinset,
    inter_eq_left.mpr hB.subset_ground, hB.ncard_eq_rank]

private lemma sum_indicator_const_toFinset {T : Set α} (hT : T.Finite) (hTE : T ⊆ M.E)
    (c : ℝ) :
    ∑ e ∈ hT.toFinset, Set.indicator M.E (fun _ ↦ c) e = (T.ncard : ℝ) * c := by
  have hsum : ∑ e ∈ hT.toFinset, Set.indicator M.E (fun _ ↦ c) e = ∑ _ ∈ hT.toFinset, c :=
    Finset.sum_congr rfl fun _ he ↦ Set.indicator_of_mem (hTE (hT.mem_toFinset.mp he)) _
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card T hT]

/-- **Uniform fractional base-polytope partition**: if `1 ≤ k` and the scaled indicator
`Set.indicator M.E (fun _ ↦ (k : ℝ)⁻¹)` lies in `M.basePolytope` for a finite matroid `M`, then
`M.E` partitions into `k` pairwise disjoint bases of `M`. -/
theorem exists_partition_isBase_of_inv_nat_indicator_mem_basePolytope [M.Finite]
    {k : ℕ} (hk : 1 ≤ k) (hx : Set.indicator M.E (fun _ ↦ (k : ℝ)⁻¹) ∈ M.basePolytope) :
    ∃ B : Fin k → Set α,
      (∀ i, M.IsBase (B i)) ∧ (⋃ i, B i) = M.E ∧ Pairwise (Disjoint on B) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbound : ∀ T ⊆ M.E, T.ncard ≤ k * M.rk T := by
    intro T hT
    have hle := sum_toFinset_of_mem_basePolytope M hx hT
    rw [sum_indicator_const_toFinset (M.ground_finite.subset hT) hT (k : ℝ)⁻¹] at hle
    have hreal : (T.ncard : ℝ) ≤ (k : ℝ) * (M.rk T : ℝ) := by
      rwa [mul_inv_le_iff₀ hk_pos, mul_comm] at hle
    exact_mod_cast hreal
  have hcard : M.E.ncard = k * M.rank := by
    have heq := sum_ground_eq_rank_of_mem_basePolytope M hx
    rw [sum_indicator_const_toFinset M.ground_finite Subset.rfl (k : ℝ)⁻¹] at heq
    have hreal : (M.E.ncard : ℝ) = (k : ℝ) * (M.rank : ℝ) := by
      calc (M.E.ncard : ℝ) = (M.E.ncard : ℝ) * (k : ℝ)⁻¹ * (k : ℝ) := by
            field_simp [hk_pos.ne']
        _ = (k : ℝ) * (M.rank : ℝ) := by rw [heq, mul_comm]
    exact_mod_cast hreal
  exact exists_partition_isBase_of_rk_eq hbound hcard

/-- **Two-base midpoint corollary (general ground set)**: if
`Set.indicator M.E (fun _ ↦ (1 / 2 : ℝ)) ∈ M.basePolytope` for a finite matroid `M`, then
`M.E.ncard` is even and `M.E` partitions into two disjoint bases `B₁` and `B₂`. -/
theorem even_ncard_and_exists_disjoint_isBase_of_half_indicator_mem_basePolytope [M.Finite]
    (hx : Set.indicator M.E (fun _ ↦ (1 / 2 : ℝ)) ∈ M.basePolytope) :
    Even M.E.ncard ∧
      ∃ B₁ B₂ : Set α, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E := by
  have hx' : Set.indicator M.E (fun _ ↦ ((2 : ℕ) : ℝ)⁻¹) ∈ M.basePolytope := by
    simpa only [Nat.cast_ofNat, one_div] using hx
  obtain ⟨B, hB, hcov, hdisj⟩ :=
    exists_partition_isBase_of_inv_nat_indicator_mem_basePolytope (by omega : 1 ≤ 2) hx'
  have heven : Even M.E.ncard := by
    have hsum : M.E.ncard = (B 0).ncard + (B 1).ncard := by
      rw [← hcov, ncard_iUnion_of_finite (fun i ↦ (hB i).finite) hdisj,
        finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    rw [hsum, (hB 0).ncard_eq_rank, (hB 1).ncard_eq_rank]
    exact ⟨M.rank, by ring⟩
  refine ⟨heven, B 0, B 1, hB 0, hB 1, hdisj (by decide : (0 : Fin 2) ≠ 1), ?_⟩
  rw [← hcov]
  ext e
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two]

/-- **Base-polytope midpoint equivalence**: for a finite matroid `M`,
`Set.indicator M.E (fun _ ↦ (1 / 2 : ℝ)) ∈ M.basePolytope` if and only if `M.E` partitions into
two disjoint bases. -/
theorem half_indicator_mem_basePolytope_iff_exists_disjoint_isBase [M.Finite] :
    Set.indicator M.E (fun _ ↦ (1 / 2 : ℝ)) ∈ M.basePolytope ↔
      ∃ B₁ B₂ : Set α, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E := by
  constructor
  · exact fun hx ↦ (even_ncard_and_exists_disjoint_isBase_of_half_indicator_mem_basePolytope hx).2
  · rintro ⟨B₁, B₂, hB₁, hB₂, hdisj, hcov⟩
    have hconv : (1 / 2 : ℝ) • Set.indicator B₁ (1 : α → ℝ) +
        (1 / 2 : ℝ) • Set.indicator B₂ (1 : α → ℝ) ∈ M.basePolytope :=
      (convex_basePolytope M) (indicator_mem_basePolytope hB₁)
        (indicator_mem_basePolytope hB₂) (by norm_num) (by norm_num) (by norm_num)
    convert hconv using 1
    ext e
    by_cases he₁ : e ∈ B₁ <;> by_cases he₂ : e ∈ B₂
    · exact absurd (disjoint_left.mp hdisj he₁ he₂) id
    · have heE : e ∈ M.E := hcov ▸ Or.inl he₁
      simp [Set.indicator, heE, he₁, he₂]
    · have heE : e ∈ M.E := hcov ▸ Or.inr he₂
      simp [Set.indicator, heE, he₁, he₂]
    · have heE : e ∉ M.E := fun h ↦ by
        rw [← hcov] at h
        exact h.elim he₁ he₂
      simp [Set.indicator, heE, he₁, he₂]

/-- **Two-base midpoint corollary (full finite type)**: when `[Fintype α]` and `M.E = Set.univ`,
`(fun _ ↦ (1 / 2 : ℝ)) ∈ M.basePolytope` implies `Even (Fintype.card α)` and the existence of two
disjoint complementary bases of `M`. -/
theorem even_ncard_and_exists_disjoint_isBase_of_const_half_mem_basePolytope [Fintype α]
    (hE : M.E = Set.univ) (hx : (fun _ : α ↦ (1 / 2 : ℝ)) ∈ M.basePolytope) :
    Even (Fintype.card α) ∧
      ∃ B₁ B₂ : Set α, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Set.univ := by
  have hx' : Set.indicator M.E (fun _ ↦ (1 / 2 : ℝ)) ∈ M.basePolytope := by
    rwa [hE, Set.indicator_univ]
  obtain ⟨heven, B₁, B₂, hB₁, hB₂, hdisj, hcov⟩ :=
    even_ncard_and_exists_disjoint_isBase_of_half_indicator_mem_basePolytope hx'
  rw [hE, ncard_univ, Nat.card_eq_fintype_card] at heven
  rw [hE] at hcov
  exact ⟨heven, B₁, B₂, hB₁, hB₂, hdisj, hcov⟩

/-- Characterization of `(fun _ : α ↦ (1 / 2 : ℝ)) ∈ M.basePolytope` when `M.E = Set.univ` on a
finite ambient type. -/
theorem const_half_mem_basePolytope_iff_exists_disjoint_isBase [Finite α]
    (hE : M.E = Set.univ) :
    (fun _ : α ↦ (1 / 2 : ℝ)) ∈ M.basePolytope ↔
      ∃ B₁ B₂ : Set α, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Set.univ := by
  let _ : M.Finite := ⟨Set.toFinite M.E⟩
  have h1 : (fun _ : α ↦ (1 / 2 : ℝ)) = Set.indicator M.E (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [hE, Set.indicator_univ]
  rw [h1, half_indicator_mem_basePolytope_iff_exists_disjoint_isBase, hE]

end BasePolytopeCorollaries

section Witnesses

-- Positive partitionability example on `U_{1,2}`: two disjoint bases `{0}` and `{1}`, midpoint
-- `1 / 2` in `(unif 1 2).basePolytope`, and even ground-set cardinality.
example :
    (∃ B : Fin 2 → Set (Fin 2),
      (∀ i, (unif 1 2).IsBase (B i)) ∧ (⋃ i, B i) = (unif 1 2).E ∧
        Pairwise (Disjoint on B)) ∧
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ (unif 1 2).basePolytope ∧
      Even (unif 1 2).E.ncard := by
  have hB0 : (unif 1 2).IsBase ({(0 : Fin 2)} : Set (Fin 2)) := by
    rw [unif_isBase_iff (by omega : 1 ≤ 2)]; simp
  have hB1 : (unif 1 2).IsBase ({(1 : Fin 2)} : Set (Fin 2)) := by
    rw [unif_isBase_iff (by omega : 1 ≤ 2)]; simp
  have hdisj : Disjoint ({(0 : Fin 2)} : Set (Fin 2)) {(1 : Fin 2)} :=
    Set.disjoint_singleton.mpr (by decide)
  have hcov : ({(0 : Fin 2)} : Set (Fin 2)) ∪ {(1 : Fin 2)} = Set.univ := by
    ext x
    fin_cases x <;> simp
  have hhalf : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ (unif 1 2).basePolytope :=
    (const_half_mem_basePolytope_iff_exists_disjoint_isBase (unif_ground 1 2)).mpr
      ⟨{0}, {1}, hB0, hB1, hdisj, hcov⟩
  have hpart : ∃ B : Fin 2 → Set (Fin 2),
      (∀ i, (unif 1 2).IsBase (B i)) ∧ (⋃ i, B i) = (unif 1 2).E ∧
        Pairwise (Disjoint on B) := by
    refine ⟨![{0}, {1}], fun i ↦ by fin_cases i <;> assumption, ?_, ?_⟩
    · rw [unif_ground, ← hcov]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mem_union]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij
  have heven : Even (unif 1 2).E.ncard := by
    rw [unif_ground, ncard_univ, Nat.card_fin]
    exact ⟨1, rfl⟩
  exact ⟨hpart, hhalf, heven⟩

/-- **Negative partition theorem (`U_{1,3}`)**: `unif 1 3` on `Fin 3` cannot be partitioned into
two independent sets (hence not into two bases), and `(fun _ : Fin 3 ↦ (1 / 2 : ℝ))` does not lie
in `(unif 1 3).basePolytope`. -/
theorem unif_one_three_not_partitionable :
    (¬ ∃ I : Fin 2 → Set (Fin 3),
      (∀ i, (unif 1 3).Indep (I i)) ∧ (⋃ i, I i) = (unif 1 3).E ∧
        Pairwise (Disjoint on I)) ∧
      (¬ ∃ B : Fin 2 → Set (Fin 3),
        (∀ i, (unif 1 3).IsBase (B i)) ∧ (⋃ i, B i) = (unif 1 3).E ∧
          Pairwise (Disjoint on B)) ∧
      (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∉ (unif 1 3).basePolytope := by
  have hnot_indep : ¬ ∃ I : Fin 2 → Set (Fin 3),
      (∀ i, (unif 1 3).Indep (I i)) ∧ (⋃ i, I i) = (unif 1 3).E ∧
        Pairwise (Disjoint on I) := by
    rw [exists_partition_indep_iff]
    intro h
    have hbad := h Set.univ (by simp)
    rw [unif_rk_eq, ncard_univ, Nat.card_fin] at hbad
    omega
  refine ⟨hnot_indep, ?_, ?_⟩
  · rintro ⟨B, hB, hcov, hdisj⟩
    exact hnot_indep ⟨B, fun i ↦ (hB i).indep, hcov, hdisj⟩
  · intro hmem
    have heven :=
      (even_ncard_and_exists_disjoint_isBase_of_const_half_mem_basePolytope
        (unif_ground 1 3) hmem).1
    rw [Fintype.card_fin] at heven
    rcases heven with ⟨r, hr⟩
    omega

end Witnesses

end PaperLib.Matroid
