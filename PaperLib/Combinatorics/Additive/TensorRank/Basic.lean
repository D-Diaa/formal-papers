module

public import PaperLib.Combinatorics.Additive.PartitionRank.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Tensor-Rank Reindexing, Scalar-Action Extensions, and Coordinatewise Tensor Powers

This module extends the canonical tensor-rank API of
`PaperLib.Combinatorics.Additive.PartitionRank.Defs` in the `Function` namespace and introduces
coordinatewise tensor powers in the `Tensor` namespace under standard Lean axioms:

1. **Slice-rank extensions (`Function.isModeSlice_zero`, `Function.IsModeSlice.smul`,
   `Function.isModeSlice_comp_reindex`, `Function.isSlice_zero`, `Function.IsSlice.smul`,
   `Function.isSlice_comp_reindex`, `Function.hasSliceRankLe_zero`, `Function.HasSliceRankLe.smul`,
   `Function.hasSliceRankLe_comp_reindex`, `Function.hasSliceRankLe_natCard`,
   `Function.sliceRank_le_one_of_isSlice`, `Function.sliceRank_le_natCard`,
   `Function.sliceRank_comp_reindex`, `Function.hasSliceRankLe_of_sliceRank_le`,
   `Function.sliceRank_eq_zero_iff`, `Function.sliceRank_smul_le`)**: zero tensors, semiring
   scalar multiplication, mode-equivalence reindexing, and `Nat.card` fiber bounds.
2. **Partition-rank extensions (`Function.IsPartitionRankOne.smul`,
   `Function.isPartitionRankOne_comp_reindex`, `Function.hasPartitionRankLe_zero`,
   `Function.HasPartitionRankLe.smul`, `Function.hasPartitionRankLe_comp_reindex`,
   `Function.partitionRank_le_one_of_isPartitionRankOne`, `Function.partitionRank_comp_reindex`,
   `Function.hasPartitionRankLe_of_partitionRank_le`, `Function.partitionRank_eq_zero_iff`,
   `Function.partitionRank_smul_le`)**: semiring scalar multiplication, mode-equivalence
   reindexing, and attainment equivalences over finite mode sets.
3. **Coordinatewise tensor powers (`Tensor.tensorPow`, `Tensor.tensorPow_def`,
   `Tensor.tensorPow_apply`, `Tensor.tensorPow_zero`, `Tensor.tensorPow_succ`,
   `Tensor.tensorPow_comp`)**: `n`-fold tensor power on `Fin r → (Fin n → X)` and its identities.
4. **Concrete rank-`1` witnesses over `ZMod 3`**: `Function.sliceRank_diag_finOne_finTwo`,
   `Function.sliceRank_indicator_finTwo_finTwo`, and
   `Function.partitionRank_indicator_finTwo_finTwo`.

## Main declarations

* `Function.isModeSlice_zero`, `Function.IsModeSlice.smul`, `Function.isModeSlice_comp_reindex`,
  `Function.isSlice_zero`, `Function.IsSlice.smul`, `Function.isSlice_comp_reindex`,
  `Function.hasSliceRankLe_zero`, `Function.HasSliceRankLe.smul`,
  `Function.hasSliceRankLe_comp_reindex`, `Function.hasSliceRankLe_natCard`,
  `Function.sliceRank_le_one_of_isSlice`, `Function.sliceRank_le_natCard`,
  `Function.sliceRank_comp_reindex`, `Function.hasSliceRankLe_of_sliceRank_le`,
  `Function.sliceRank_eq_zero_iff`, `Function.sliceRank_smul_le`: slice rank extensions.
* `Function.IsPartitionRankOne.smul`, `Function.isPartitionRankOne_comp_reindex`,
  `Function.hasPartitionRankLe_zero`, `Function.HasPartitionRankLe.smul`,
  `Function.hasPartitionRankLe_comp_reindex`,
  `Function.partitionRank_le_one_of_isPartitionRankOne`, `Function.partitionRank_comp_reindex`,
  `Function.hasPartitionRankLe_of_partitionRank_le`, `Function.partitionRank_eq_zero_iff`,
  `Function.partitionRank_smul_le`: partition rank extensions.
* `Tensor.tensorPow`, `Tensor.tensorPow_def`, `Tensor.tensorPow_apply`, `Tensor.tensorPow_zero`,
  `Tensor.tensorPow_succ`, `Tensor.tensorPow_comp`: coordinatewise tensor power API.
* `Function.sliceRank_diag_finOne_finTwo`, `Function.sliceRank_indicator_finTwo_finTwo`,
  `Function.partitionRank_indicator_finTwo_finTwo`: concrete witnesses over `ZMod 3`.
-/

public section

open PaperLib

namespace Function

open PaperLib.Function

private lemma rankLe_reindex {α α' F : Type*} [AddCommMonoid F] {P' : (α' → F) → Prop}
    {P : (α → F) → Prop} (e : α' ≃ α) (hP : ∀ f : α → F, P' (fun x' ↦ f (e x')) ↔ P f)
    (T : α → F) (m k : ℕ) :
    (∃ s' : Fin m → (α' → F), m ≤ k ∧ (∀ a, P' (s' a)) ∧ (fun x' ↦ T (e x')) = ∑ a, s' a) ↔
      (∃ s : Fin m → (α → F), m ≤ k ∧ (∀ a, P (s a)) ∧ T = ∑ a, s a) := by
  constructor
  · rintro ⟨s', hm, hs', hT⟩
    refine ⟨fun a x ↦ s' a (e.symm x), hm, fun a ↦ (hP _).mp (by simpa using hs' a), ?_⟩
    ext x
    have hx := congrFun hT (e.symm x)
    rw [e.apply_symm_apply] at hx
    simpa using hx
  · rintro ⟨s, hm, hs, rfl⟩
    exact ⟨fun a x' ↦ s a (e x'), hm, fun a ↦ (hP _).mpr (hs a), by ext x'; simp⟩

/-! ### 1. Slice-Rank Extensions -/

section Slice

variable {ι : Type*} {X : ι → Type*} {R : Type*} [CommSemiring R]

/-- The zero tensor is a mode-`i` slice for every mode `i`. -/
theorem isModeSlice_zero (i : ι) : IsModeSlice i (0 : ((j : ι) → X j) → R) :=
  ⟨0, 0, fun _ ↦ (zero_mul 0).symm⟩

/-- Scalar multiplication by any semiring element preserves mode-`i` slices. -/
theorem IsModeSlice.smul {i : ι} {T : ((j : ι) → X j) → R} (h : IsModeSlice i T) (c : R) :
    IsModeSlice i (c • T) :=
  let ⟨f, g, hT⟩ := h
  ⟨c • f, g, fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul, hT x, mul_assoc]⟩

/-- Reindexing modes along `e : ι' ≃ ι` maps `IsModeSlice i'` to `IsModeSlice (e i')`. -/
theorem isModeSlice_comp_reindex {ι' : Type*} (T : ((j : ι) → X j) → R) (e : ι' ≃ ι) (i' : ι') :
    IsModeSlice i' (fun x' ↦ T (Equiv.piCongrLeft X e x')) ↔ IsModeSlice (e i') T := by
  constructor
  · rintro ⟨f', g', hT⟩
    refine ⟨f', fun v ↦ g' (fun j' ↦ v ⟨e j'.1, e.injective.ne j'.2⟩), fun x ↦ ?_⟩
    have hs := hT ((Equiv.piCongrLeft X e).symm x)
    dsimp only at hs
    rw [(Equiv.piCongrLeft X e).apply_symm_apply] at hs
    simpa only [Equiv.piCongrLeft_symm_apply] using hs
  · rintro ⟨f, g, hT⟩
    let eSub : {j' : ι' // j' ≠ i'} ≃ {j : ι // j ≠ e i'} :=
      ⟨fun j' ↦ ⟨e j'.1, e.injective.ne j'.2⟩,
       fun j ↦ ⟨e.symm j.1, fun h ↦ j.2 (e.symm_apply_eq.mp h)⟩,
       fun j' ↦ Subtype.ext (e.symm_apply_apply j'.1),
       fun j ↦ Subtype.ext (e.apply_symm_apply j.1)⟩
    refine ⟨f, fun v' ↦ g (Equiv.piCongrLeft (fun j : {j : ι // j ≠ e i'} ↦ X j.1) eSub v'),
      fun x' ↦ ?_⟩
    dsimp only
    rw [hT, Equiv.piCongrLeft_apply_apply]
    congr 2
    ext j
    obtain ⟨j', rfl⟩ := eSub.surjective j
    rw [Equiv.piCongrLeft_apply_apply (fun j : {j : ι // j ≠ e i'} ↦ X j.1) eSub]
    exact Equiv.piCongrLeft_apply_apply X e x' j'.1

/-- On a nonempty mode set `ι`, the zero tensor is a slice. -/
theorem isSlice_zero [Nonempty ι] : IsSlice (0 : ((j : ι) → X j) → R) :=
  ⟨Classical.arbitrary ι, isModeSlice_zero _⟩

/-- Scalar multiplication by any semiring element preserves slices. -/
theorem IsSlice.smul {T : ((j : ι) → X j) → R} (h : IsSlice T) (c : R) : IsSlice (c • T) :=
  let ⟨i, hi⟩ := h; ⟨i, IsModeSlice.smul hi c⟩

/-- Mode reindexing along an equivalence `e : ι' ≃ ι` preserves `IsSlice`. -/
theorem isSlice_comp_reindex {ι' : Type*} (T : ((j : ι) → X j) → R) (e : ι' ≃ ι) :
    IsSlice (fun x' ↦ T (Equiv.piCongrLeft X e x')) ↔ IsSlice T :=
  ⟨fun ⟨i', hi'⟩ ↦ ⟨e i', (isModeSlice_comp_reindex T e i').mp hi'⟩,
   fun ⟨i, hi⟩ ↦ ⟨e.symm i, (isModeSlice_comp_reindex T e (e.symm i)).mpr
     (by simpa only [e.apply_symm_apply] using hi)⟩⟩

/-- The zero tensor has slice rank at most `k` for every `k : ℕ`. -/
theorem hasSliceRankLe_zero (k : ℕ) : HasSliceRankLe (0 : ((j : ι) → X j) → R) k :=
  ⟨0, Fin.elim0, Nat.zero_le k, fun a ↦ a.elim0, by simp⟩

/-- Scalar multiplication by any semiring element preserves `HasSliceRankLe`. -/
theorem HasSliceRankLe.smul {T : ((j : ι) → X j) → R} {k : ℕ} (h : HasSliceRankLe T k) (c : R) :
    HasSliceRankLe (c • T) k := by
  rcases h with ⟨m, s, hm, hs, rfl⟩
  refine ⟨m, fun a ↦ c • s a, hm, fun a ↦ IsSlice.smul (hs a) c, ?_⟩
  ext x
  simp [Finset.mul_sum]

/-- Mode reindexing along an equivalence `e : ι' ≃ ι` preserves `HasSliceRankLe`. -/
theorem hasSliceRankLe_comp_reindex {ι' : Type*} (T : ((j : ι) → X j) → R) (e : ι' ≃ ι) (k : ℕ) :
    HasSliceRankLe (fun x' ↦ T (Equiv.piCongrLeft X e x')) k ↔ HasSliceRankLe T k := by
  rw [hasSliceRankLe_def, hasSliceRankLe_def]
  exact exists_congr fun m ↦
    rankLe_reindex (Equiv.piCongrLeft X e) (fun f ↦ isSlice_comp_reindex f e) T m k

/-- Expanding along a finite fiber `X i₀` yields `HasSliceRankLe T (Nat.card (X i₀))`. -/
theorem hasSliceRankLe_natCard (i₀ : ι) [Finite (X i₀)] (T : ((j : ι) → X j) → R) :
    HasSliceRankLe T (Nat.card (X i₀)) := by
  classical
  have hfin : Fintype (X i₀) := Fintype.ofFinite (X i₀)
  let e : Fin (Nat.card (X i₀)) ≃ X i₀ :=
    (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  refine ⟨Nat.card (X i₀),
    fun a x ↦ (if x i₀ = e a then 1 else 0) * T (insertCoord i₀ (e a) fun j ↦ x j.1),
    le_rfl,
    fun a ↦ ⟨i₀, fun u ↦ if u = e a then 1 else 0, fun v ↦ T (insertCoord i₀ (e a) v),
      fun _ ↦ rfl⟩, ?_⟩
  ext x
  simp only [Finset.sum_apply]
  let g : X i₀ → R := fun b ↦ (if x i₀ = b then 1 else 0) * T (insertCoord i₀ b fun j ↦ x j.1)
  change T x = ∑ a, g (e a)
  rw [Equiv.sum_comp e g, Finset.sum_eq_single (x i₀)
    (fun b _ hba ↦ by simp [g, Ne.symm hba]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [g, ↓reduceIte, one_mul, insertCoord_restrict_self]

/-- Every slice has slice rank at most `1`. -/
theorem sliceRank_le_one_of_isSlice {T : ((j : ι) → X j) → R} (h : IsSlice T) : sliceRank T ≤ 1 :=
  h.hasSliceRankLe_one.sliceRank_le

/-- For every mode `i` with `[Finite (X i)]`, `sliceRank T ≤ Nat.card (X i)`. -/
theorem sliceRank_le_natCard (T : ((j : ι) → X j) → R) (i : ι) [Finite (X i)] :
    sliceRank T ≤ Nat.card (X i) :=
  (hasSliceRankLe_natCard i T).sliceRank_le

/-- Mode reindexing along an equivalence `e : ι' ≃ ι` preserves slice rank. -/
@[simp]
theorem sliceRank_comp_reindex {ι' : Type*} (T : ((j : ι) → X j) → R) (e : ι' ≃ ι) :
    sliceRank (fun x' ↦ T (Equiv.piCongrLeft X e x')) = sliceRank T := by
  simp only [sliceRank_def, hasSliceRankLe_comp_reindex]

section SliceRankFinite

variable [Finite ι] [Nonempty ι] [∀ j, Finite (X j)]

/-- On a finite nonempty mode set with finite fibers, `sliceRank T ≤ k` implies
`HasSliceRankLe T k`. -/
theorem hasSliceRankLe_of_sliceRank_le {T : ((j : ι) → X j) → R} {k : ℕ} (h : sliceRank T ≤ k) :
    HasSliceRankLe T k :=
  sliceRank_le_iff.mp h

/-- On a finite nonempty mode set with finite fibers, `sliceRank T = 0` iff `T = 0`. -/
theorem sliceRank_eq_zero_iff (T : ((j : ι) → X j) → R) : sliceRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, sliceRank_le_iff, hasSliceRankLe_zero_iff]

/-- Scalar multiplication by any semiring element does not increase slice rank. -/
theorem sliceRank_smul_le (c : R) (T : ((j : ι) → X j) → R) : sliceRank (c • T) ≤ sliceRank T :=
  (HasSliceRankLe.smul (hasSliceRankLe_sliceRank T) c).sliceRank_le

end SliceRankFinite

end Slice

/-! ### 2. Partition-Rank Extensions -/

section PartitionRank

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {R : Type*} [CommSemiring R]

/-- Scalar multiplication by any semiring element preserves partition rank one. -/
theorem IsPartitionRankOne.smul {T : ((j : ι) → X j) → R} (h : IsPartitionRankOne T) (c : R) :
    IsPartitionRankOne (c • T) := by
  rw [isPartitionRankOne_iff_bipartition] at h ⊢
  rcases h with ⟨A, hA, hAc, f, g, hT⟩
  exact ⟨A, hA, hAc, c • f, g, fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul, hT x, mul_assoc]⟩

/-- Mode reindexing along an equivalence `e : ι' ≃ ι` preserves `IsPartitionRankOne`. -/
theorem isPartitionRankOne_comp_reindex {ι' : Type*} [Fintype ι'] (T : ((j : ι) → X j) → R)
    (e : ι' ≃ ι) :
    IsPartitionRankOne (fun x' ↦ T (Equiv.piCongrLeft X e x')) ↔ IsPartitionRankOne T := by
  rw [isPartitionRankOne_iff_bipartition, isPartitionRankOne_iff_bipartition]
  constructor
  · rintro ⟨A', ⟨a', ha'⟩, ⟨b', hb'⟩, f', g', hT⟩
    refine ⟨e '' A', ⟨e a', Set.mem_image_of_mem e ha'⟩,
      ⟨e b', fun h ↦ hb' (e.injective.mem_set_image.mp h)⟩,
      fun u ↦ f' (fun i' ↦ u ⟨e i'.1, Set.mem_image_of_mem e i'.2⟩),
      fun v ↦ g' (fun j' ↦ v ⟨e j'.1, fun h ↦ j'.2 (e.injective.mem_set_image.mp h)⟩),
      fun x ↦ ?_⟩
    have hstep := hT ((Equiv.piCongrLeft X e).symm x)
    rw [(Equiv.piCongrLeft X e).apply_symm_apply] at hstep
    simpa only [Equiv.piCongrLeft_symm_apply] using hstep
  · rintro ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, f, g, hT⟩
    let A' : Set ι' := e ⁻¹' A
    have heA : A' = e ⁻¹' A := rfl
    let eA : A' ≃ A :=
      ⟨fun i' ↦ ⟨e i'.1, i'.2⟩, fun i ↦ ⟨e.symm i.1, by simp [A', i.2]⟩,
       fun i' ↦ Subtype.ext (e.symm_apply_apply i'.1),
       fun i ↦ Subtype.ext (e.apply_symm_apply i.1)⟩
    let eAc : ↑A'ᶜ ≃ ↑Aᶜ :=
      ⟨fun j' ↦ ⟨e j'.1, j'.2⟩, fun j ↦ ⟨e.symm j.1, by simp [A', show j.1 ∉ A from j.2]⟩,
       fun j' ↦ Subtype.ext (e.symm_apply_apply j'.1),
       fun j ↦ Subtype.ext (e.apply_symm_apply j.1)⟩
    refine ⟨A', ⟨e.symm a, by simp [A', ha]⟩, ⟨e.symm b, by simp [A', show b ∉ A from hb]⟩,
      fun u' ↦ f (Equiv.piCongrLeft (fun i : A ↦ X i.1) eA u'),
      fun v' ↦ g (Equiv.piCongrLeft (fun j : ↑Aᶜ ↦ X j.1) eAc v'), fun x' ↦ ?_⟩
    dsimp only
    rw [hT]
    congr 1
    · congr 1; ext i
      obtain ⟨i', rfl⟩ := eA.surjective i
      rw [Equiv.piCongrLeft_apply_apply (fun i : A ↦ X i.1) eA]
      exact Equiv.piCongrLeft_apply_apply X e x' i'.1
    · congr 1; ext j
      obtain ⟨j', rfl⟩ := eAc.surjective j
      rw [Equiv.piCongrLeft_apply_apply (fun j : ↑Aᶜ ↦ X j.1) eAc]
      exact Equiv.piCongrLeft_apply_apply X e x' j'.1

/-- The zero tensor has partition rank at most `k` for every `k : ℕ`. -/
theorem hasPartitionRankLe_zero (k : ℕ) : HasPartitionRankLe (0 : ((j : ι) → X j) → R) k :=
  ⟨0, Fin.elim0, Nat.zero_le k, fun a ↦ a.elim0, by simp⟩

/-- Scalar multiplication by any semiring element preserves `HasPartitionRankLe`. -/
theorem HasPartitionRankLe.smul {T : ((j : ι) → X j) → R} {k : ℕ} (h : HasPartitionRankLe T k)
    (c : R) : HasPartitionRankLe (c • T) k := by
  rcases h with ⟨m, s, hm, hs, rfl⟩
  refine ⟨m, fun a ↦ c • s a, hm, fun a ↦ IsPartitionRankOne.smul (hs a) c, ?_⟩
  ext x
  simp [Finset.mul_sum]

/-- Mode reindexing along an equivalence `e : ι' ≃ ι` preserves `HasPartitionRankLe`. -/
theorem hasPartitionRankLe_comp_reindex {ι' : Type*} [Fintype ι'] (T : ((j : ι) → X j) → R)
    (e : ι' ≃ ι) (k : ℕ) :
    HasPartitionRankLe (fun x' ↦ T (Equiv.piCongrLeft X e x')) k ↔ HasPartitionRankLe T k := by
  rw [hasPartitionRankLe_def, hasPartitionRankLe_def]
  exact exists_congr fun m ↦
    rankLe_reindex (Equiv.piCongrLeft X e) (fun f ↦ isPartitionRankOne_comp_reindex f e) T m k

/-- Every partition-rank-one tensor has partition rank at most `1`. -/
theorem partitionRank_le_one_of_isPartitionRankOne {T : ((j : ι) → X j) → R}
    (h : IsPartitionRankOne T) : partitionRank T ≤ 1 :=
  h.hasPartitionRankLe_one.partitionRank_le

/-- Mode reindexing along an equivalence `e : ι' ≃ ι` preserves partition rank. -/
@[simp]
theorem partitionRank_comp_reindex {ι' : Type*} [Fintype ι'] (T : ((j : ι) → X j) → R)
    (e : ι' ≃ ι) :
    partitionRank (fun x' ↦ T (Equiv.piCongrLeft X e x')) = partitionRank T := by
  simp only [partitionRank_def, hasPartitionRankLe_comp_reindex]

section PartitionRankFinite

variable [∀ j, Finite (X j)]

/-- When `2 ≤ Fintype.card ι` and each coordinate fiber is finite, `partitionRank T ≤ k` implies
`HasPartitionRankLe T k`. -/
theorem hasPartitionRankLe_of_partitionRank_le (hι : 2 ≤ Fintype.card ι)
    {T : ((j : ι) → X j) → R} {k : ℕ} (h : partitionRank T ≤ k) : HasPartitionRankLe T k :=
  (partitionRank_le_iff hι).mp h

/-- When `2 ≤ Fintype.card ι` and each coordinate fiber is finite, `partitionRank T = 0` iff
`T = 0`. -/
theorem partitionRank_eq_zero_iff (hι : 2 ≤ Fintype.card ι) (T : ((j : ι) → X j) → R) :
    partitionRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, partitionRank_le_iff hι, hasPartitionRankLe_zero_iff]

/-- Scalar multiplication by any semiring element does not increase partition rank. -/
theorem partitionRank_smul_le (c : R) (T : ((j : ι) → X j) → R) :
    partitionRank (c • T) ≤ partitionRank T := by
  by_cases hι : 2 ≤ Fintype.card ι
  · exact (HasPartitionRankLe.smul (hasPartitionRankLe_partitionRank hι T) c).partitionRank_le
  · have hpr0 : partitionRank (c • T) = 0 := by
      by_cases hcT : c • T = 0
      · rw [hcT, partitionRank_zero]
      · have hemp : {r : ℕ | HasPartitionRankLe (c • T) r} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨m, S, -, hS, hsum⟩
          rcases m with _ | m
          · exact hcT (by simpa using hsum)
          · obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ :=
              isPartitionRankOne_iff_bipartition.mp (hS 0)
            have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨a, b, fun h ↦ hb (h ▸ ha)⟩
            omega
        simp [partitionRank_def, hemp]
    rw [hpr0]
    exact Nat.zero_le _

end PartitionRankFinite

end PartitionRank

/-! ### 3. Concrete Rank-One Witnesses over `ZMod 3` -/

section Witnesses

private lemma isSlice_indicator_finTwo_finTwo :
    IsSlice (fun x : Fin 2 → Fin 2 ↦ if x 0 = 0 ∧ x 1 = 0 then (1 : ZMod 3) else 0) :=
  ⟨0, fun u ↦ if u = 0 then 1 else 0, fun v ↦ if v ⟨1, by decide⟩ = 0 then 1 else 0, fun x ↦ by
    dsimp only; split_ifs with h01 h0 h1 <;> simp_all⟩

/-- Sharpness witness: on `Fin 1 → Fin 2`, the diagonal indicator (`ZMod 3`) has slice rank `1`.
-/
theorem sliceRank_diag_finOne_finTwo :
    sliceRank (fun x : Fin 1 → Fin 2 ↦ if ∀ i, x i = x 0 then (1 : ZMod 3) else 0) = 1 := by
  let D : (Fin 1 → Fin 2) → ZMod 3 := fun x ↦ if ∀ i, x i = x 0 then 1 else 0
  have hslice : IsSlice D := ⟨0, fun _ ↦ 1, fun _ ↦ 1, fun x ↦ by
    have hall : ∀ i : Fin 1, x i = x 0 := fun i ↦ by rw [Subsingleton.elim i 0]
    simp [D]⟩
  have hle : sliceRank D ≤ 1 := sliceRank_le_one_of_isSlice hslice
  have hne : sliceRank D ≠ 0 := by
    intro h0
    have hval := congrFun ((sliceRank_eq_zero_iff D).mp h0) (fun _ ↦ 0)
    simp [D] at hval
  change sliceRank D = 1
  omega

/-- Concrete witness: the `(0, 0)` indicator on `Fin 2 → Fin 2` over `ZMod 3` has slice rank `1`.
-/
theorem sliceRank_indicator_finTwo_finTwo :
    sliceRank (fun x : Fin 2 → Fin 2 ↦ if x 0 = 0 ∧ x 1 = 0 then (1 : ZMod 3) else 0) = 1 := by
  let S : (Fin 2 → Fin 2) → ZMod 3 := fun x ↦ if x 0 = 0 ∧ x 1 = 0 then 1 else 0
  have hle : sliceRank S ≤ 1 := sliceRank_le_one_of_isSlice isSlice_indicator_finTwo_finTwo
  have hne : sliceRank S ≠ 0 := by
    intro h0
    have hval := congrFun ((sliceRank_eq_zero_iff S).mp h0) (fun _ ↦ 0)
    simp [S] at hval
  change sliceRank S = 1
  omega

/-- Witness: the `(0, 0)` indicator on `Fin 2 → Fin 2` (`ZMod 3`) has partition rank `1`. -/
theorem partitionRank_indicator_finTwo_finTwo :
    partitionRank (fun x : Fin 2 → Fin 2 ↦ if x 0 = 0 ∧ x 1 = 0 then (1 : ZMod 3) else 0) = 1 := by
  let S : (Fin 2 → Fin 2) → ZMod 3 := fun x ↦ if x 0 = 0 ∧ x 1 = 0 then 1 else 0
  have hle : partitionRank S ≤ 1 := partitionRank_le_one_of_isPartitionRankOne
    (isSlice_indicator_finTwo_finTwo.isPartitionRankOne (by decide))
  have hne : partitionRank S ≠ 0 := by
    intro h0
    have hval := congrFun ((partitionRank_eq_zero_iff (by decide) S).mp h0) (fun _ ↦ 0)
    simp [S] at hval
  change partitionRank S = 1
  omega

end Witnesses

end Function

/-! ### 4. Coordinatewise Tensor Power -/

namespace Tensor

section TensorPower

/-- The `n`-th coordinatewise tensor power of `T : (Fin r → X) → F`, acting on
`Fin r → (Fin n → X)` by `∏ j : Fin n, T (fun i ↦ x i j)`. -/
def tensorPow {r : ℕ} {X F : Type*} [CommSemiring F] (T : (Fin r → X) → F) (n : ℕ) :
    (Fin r → (Fin n → X)) → F := fun x ↦ ∏ j : Fin n, T (fun i ↦ x i j)

/-- Definitional unfolding of `tensorPow`. -/
theorem tensorPow_def {r : ℕ} {X F : Type*} [CommSemiring F] (T : (Fin r → X) → F) (n : ℕ) :
    tensorPow T n = fun x ↦ ∏ j : Fin n, T (fun i ↦ x i j) := by rfl

/-- Evaluation of `tensorPow T n` at a tuple `x : Fin r → (Fin n → X)`. -/
@[simp, grind =]
theorem tensorPow_apply {r : ℕ} {X F : Type*} [CommSemiring F] (T : (Fin r → X) → F) (n : ℕ)
    (x : Fin r → (Fin n → X)) : tensorPow T n x = ∏ j : Fin n, T (fun i ↦ x i j) := by rfl

/-- The `0`-th coordinatewise tensor power is identically `1`. -/
theorem tensorPow_zero {r : ℕ} {X F : Type*} [CommSemiring F] (T : (Fin r → X) → F) :
    tensorPow T 0 = fun _ ↦ 1 := by ext x; simp

/-- Recurrence for the `(n + 1)`-th coordinatewise tensor power. -/
theorem tensorPow_succ {r : ℕ} {X F : Type*} [CommSemiring F] (T : (Fin r → X) → F) (n : ℕ)
    (x : Fin r → (Fin (n + 1) → X)) :
    tensorPow T (n + 1) x = T (fun i ↦ x i 0) * tensorPow T n (fun i j ↦ x i j.succ) := by
  simp only [tensorPow_apply, Fin.prod_univ_succ]

/-- Coordinatewise tensor power commutes with coordinate maps `φ : Fin r → Y → X`. -/
theorem tensorPow_comp {r : ℕ} {X Y F : Type*} [CommSemiring F] (T : (Fin r → X) → F)
    (φ : Fin r → Y → X) (n : ℕ) :
    tensorPow (fun u ↦ T (fun i ↦ φ i (u i))) n =
      fun y ↦ tensorPow T n (fun i j ↦ φ i (y i j)) := by ext y; simp

end TensorPower

end Tensor
