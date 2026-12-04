module

public import PaperLib.Combinatorics.Additive.TensorRank.Basic
public import PaperLib.Combinatorics.Additive.PartitionRank.DiagonalRank
public import Mathlib.Algebra.Field.Defs

import Mathlib.Algebra.Field.ZMod

/-!
# Naslund's Partition-Rank Diagonal Lemma and Tao's Slice-Rank Diagonal Lemma

This module derives finite-type and finite-subset diagonal extraction theorems for `partitionRank`
and `sliceRank` over arbitrary fields in the `Function` namespace by delegating to the canonical
`IsDiagonalTensor` API of `PaperLib.Combinatorics.Additive.PartitionRank.DiagonalRank` under
standard Lean axioms:

1. **Naslund's Partition-Rank Diagonal Lemma (`Function.HasPartitionRankLe.diag_card_le`,
   `Function.card_le_partitionRank_of_diagonal`, `Function.partitionRank_eq_card_of_diagonal`)**:
   Over any field `F` and finite nontrivial mode set `ι`, every diagonal tensor `D : (ι → A) → F`
   on a finite index set `A` satisfies `partitionRank D = Fintype.card A`.
2. **Tao's Slice-Rank Diagonal Lemma (`Function.HasSliceRankLe.diag_card_le`,
   `Function.card_le_sliceRank_of_diagonal`, `Function.sliceRank_eq_card_of_diagonal`)**: Under
   the same hypotheses, `sliceRank D = Fintype.card A`.
3. **Finite-subset diagonal corollaries (`Function.hasSliceRankLe_card_finset`,
   `Function.HasPartitionRankLe.diag_finset_card_le`,
   `Function.HasSliceRankLe.diag_finset_card_le`,
   `Function.card_finset_le_partitionRank_of_diagonal`,
   `Function.card_finset_le_sliceRank_of_diagonal`,
   `Function.partitionRank_eq_card_finset_of_diagonal`,
   `Function.sliceRank_eq_card_finset_of_diagonal`)**: Direct rank bounds and exact rank equalities
   for tensors `D : (ι → X) → F` diagonal on or supported on the diagonal of `A : Finset X`.
4. **Concrete witnesses**: Positive and negative witnesses on `Fin 4 → Fin 2` over `ZMod 3`.

## Main declarations

* `Function.HasPartitionRankLe.diag_card_le`, `Function.card_le_partitionRank_of_diagonal`,
  `Function.partitionRank_eq_card_of_diagonal`: Naslund's partition-rank diagonal lemma.
* `Function.HasSliceRankLe.diag_card_le`, `Function.card_le_sliceRank_of_diagonal`,
  `Function.sliceRank_eq_card_of_diagonal`: Tao's slice-rank diagonal lemma.
* `Function.hasSliceRankLe_card_finset`, `Function.HasPartitionRankLe.diag_finset_card_le`,
  `Function.HasSliceRankLe.diag_finset_card_le`,
  `Function.card_finset_le_partitionRank_of_diagonal`,
  `Function.card_finset_le_sliceRank_of_diagonal`,
  `Function.partitionRank_eq_card_finset_of_diagonal`,
  `Function.sliceRank_eq_card_finset_of_diagonal`: `Finset` diagonal corollaries.
* `Function.partitionRank_diag_finFour_finTwo`, `Function.sliceRank_diag_finFour_finTwo`,
  `Function.not_hasPartitionRankLe_diag_finFour_finTwo_one`,
  `Function.not_hasSliceRankLe_diag_finFour_finTwo_one`: concrete witnesses over `ZMod 3`.
-/

public section

namespace Function

open PaperLib.Function

/-! ### 1. Naslund's Partition-Rank Diagonal Lemma and Tao's Slice-Rank Diagonal Lemma -/

section DiagonalLemmas

private lemma isDiagonalTensor_of_diag_off {ι A F : Type*} [Zero F] {D : (ι → A) → F}
    (hdiag : ∀ a : A, D (fun _ ↦ a) ≠ 0) (hoff : ∀ x : ι → A, D x ≠ 0 → ∃ a : A, x = fun _ ↦ a) :
    IsDiagonalTensor D :=
  ⟨hdiag, fun x hx i j ↦ let ⟨a, ha⟩ := hoff x hx; by simp [ha]⟩

/-- **Naslund's Partition-Rank Diagonal Bound**: if `D : (ι → A) → F` is a diagonal tensor over a
field `F` on a finite nontrivial mode set `ι` and finite index set `A`, then any partition-rank
upper bound `r` satisfies `Fintype.card A ≤ r`. -/
theorem HasPartitionRankLe.diag_card_le {ι A F : Type*} [Fintype ι] [Nontrivial ι]
    [Fintype A] [Field F] {D : (ι → A) → F} {r : ℕ}
    (hdiag : ∀ a : A, D (fun _ ↦ a) ≠ 0) (hoff : ∀ x : ι → A, D x ≠ 0 → ∃ a : A, x = fun _ ↦ a)
    (hr : HasPartitionRankLe D r) : Fintype.card A ≤ r :=
  (card_le_partitionRank_of_isDiagonalTensor Fintype.one_lt_card
    (isDiagonalTensor_of_diag_off hdiag hoff)).trans hr.partitionRank_le

/-- **Naslund's Partition-Rank Diagonal Lemma**: for any diagonal tensor `D : (ι → A) → F` over a
field `F` on a finite nontrivial mode set `ι` and finite index set `A`,
`Fintype.card A ≤ partitionRank D`. -/
theorem card_le_partitionRank_of_diagonal {ι A F : Type*} [Fintype ι] [Nontrivial ι]
    [Fintype A] [Field F] {D : (ι → A) → F}
    (hdiag : ∀ a : A, D (fun _ ↦ a) ≠ 0) (hoff : ∀ x : ι → A, D x ≠ 0 → ∃ a : A, x = fun _ ↦ a) :
    Fintype.card A ≤ partitionRank D :=
  card_le_partitionRank_of_isDiagonalTensor Fintype.one_lt_card
    (isDiagonalTensor_of_diag_off hdiag hoff)

/-- Every diagonal tensor `D : (ι → A) → F` over a field `F` on a finite nontrivial mode set `ι`
and finite index set `A` has partition rank equal to `Fintype.card A`. -/
theorem partitionRank_eq_card_of_diagonal {ι A F : Type*} [Fintype ι] [Nontrivial ι]
    [Fintype A] [Field F] {D : (ι → A) → F}
    (hdiag : ∀ a : A, D (fun _ ↦ a) ≠ 0) (hoff : ∀ x : ι → A, D x ≠ 0 → ∃ a : A, x = fun _ ↦ a) :
    partitionRank D = Fintype.card A :=
  (isDiagonalTensor_of_diag_off hdiag hoff).partitionRank_eq_card Fintype.one_lt_card

/-- **Tao's Slice-Rank Diagonal Bound**: if `D : (ι → A) → F` is a diagonal tensor over a field
`F` on a finite nontrivial mode set `ι` and finite index set `A`, then any slice-rank upper bound
`r` satisfies `Fintype.card A ≤ r`. -/
theorem HasSliceRankLe.diag_card_le {ι A F : Type*} [Finite ι] [Nontrivial ι]
    [Fintype A] [Field F] {D : (ι → A) → F} {r : ℕ}
    (hdiag : ∀ a : A, D (fun _ ↦ a) ≠ 0) (hoff : ∀ x : ι → A, D x ≠ 0 → ∃ a : A, x = fun _ ↦ a)
    (hr : HasSliceRankLe D r) : Fintype.card A ≤ r := by
  have hι : Fintype ι := Fintype.ofFinite ι
  exact HasPartitionRankLe.diag_card_le hdiag hoff (hr.hasPartitionRankLe Fintype.one_lt_card)

/-- **Tao's General Slice-Rank Diagonal Lemma**: for any diagonal tensor `D : (ι → A) → F` over a
field `F` on a finite nontrivial mode set `ι` and finite index set `A`,
`Fintype.card A ≤ sliceRank D`. -/
theorem card_le_sliceRank_of_diagonal {ι A F : Type*} [Finite ι] [Nontrivial ι]
    [Fintype A] [Field F] {D : (ι → A) → F}
    (hdiag : ∀ a : A, D (fun _ ↦ a) ≠ 0) (hoff : ∀ x : ι → A, D x ≠ 0 → ∃ a : A, x = fun _ ↦ a) :
    Fintype.card A ≤ sliceRank D := by
  have hι : Fintype ι := Fintype.ofFinite ι
  exact (card_le_partitionRank_of_diagonal hdiag hoff).trans
    (partitionRank_le_sliceRank Fintype.one_lt_card D)

/-- Every diagonal tensor `D : (ι → A) → F` over a field `F` on a finite nontrivial mode set `ι`
and finite index set `A` has slice rank equal to `Fintype.card A`. -/
theorem sliceRank_eq_card_of_diagonal {ι A F : Type*} [Finite ι] [Nontrivial ι]
    [Fintype A] [Field F] {D : (ι → A) → F}
    (hdiag : ∀ a : A, D (fun _ ↦ a) ≠ 0) (hoff : ∀ x : ι → A, D x ≠ 0 → ∃ a : A, x = fun _ ↦ a) :
    sliceRank D = Fintype.card A := by
  have hι : Fintype ι := Fintype.ofFinite ι
  exact (isDiagonalTensor_of_diag_off hdiag hoff).sliceRank_eq_card Fintype.one_lt_card

end DiagonalLemmas

/-! ### 2. Finite-Subset Diagonal Corollaries -/

section FinsetDiagonal

/-- Any tensor `D : (ι → X) → F` over a commutative semiring `F` on a finite nonempty mode set `ι`
whose support lies inside the constant tuples of `A : Finset X` has slice rank at most `A.card`. -/
theorem hasSliceRankLe_card_finset {ι X F : Type*} [Finite ι] [Nonempty ι] [CommSemiring F]
    {A : Finset X} {D : (ι → X) → F} (hoff : ∀ x : ι → X, D x ≠ 0 → ∃ a ∈ A, x = fun _ ↦ a) :
    HasSliceRankLe D A.card := by
  classical
  have hι : Fintype ι := Fintype.ofFinite ι
  let i₀ : ι := Classical.arbitrary ι
  let e : Fin A.card ≃ {a : X // a ∈ A} := A.equivFin.symm
  let eErase : {j : ι // j ≠ i₀} ≃ {j : ι // j ∈ Finset.univ.erase i₀} :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
     fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨A.card, fun k x ↦ D (fun _ ↦ (e k).1) * ∏ i : ι, (if x i = (e k).1 then 1 else 0),
    le_rfl, fun k ↦ ⟨i₀, ?_⟩, ?_⟩
  · rw [isModeSlice_iff]
    refine ⟨fun u ↦ D (fun _ ↦ (e k).1) * (if u = (e k).1 then 1 else 0),
      fun v ↦ ∏ j : {j : ι // j ≠ i₀}, (if v j = (e k).1 then 1 else 0), fun x ↦ ?_⟩
    dsimp only
    rw [mul_assoc]
    congr 1
    let h : ι → F := fun i ↦ if x i = (e k).1 then 1 else 0
    change ∏ i : ι, h i = h i₀ * ∏ j : {j : ι // j ≠ i₀}, h (eErase j).1
    rw [Equiv.prod_comp eErase (fun j : {j : ι // j ∈ Finset.univ.erase i₀} ↦ h j.1),
      Finset.prod_coe_sort (Finset.univ.erase i₀) h,
      Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i₀)]
  · ext x
    simp only [Finset.sum_apply]
    let g : X → F := fun a ↦ D (fun _ ↦ a) * ∏ i : ι, (if x i = a then 1 else 0)
    change D x = ∑ k : Fin A.card, g (e k).1
    rw [Equiv.sum_comp e (fun a : {a : X // a ∈ A} ↦ g a.1), Finset.sum_coe_sort A g]
    by_cases hx : ∃ a ∈ A, x = fun _ ↦ a
    · rcases hx with ⟨a₀, ha₀, rfl⟩
      rw [Finset.sum_eq_single a₀]
      · simp [g]
      · intro b _ hba
        have hp : (∏ _i : ι, (if a₀ = b then (1 : F) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Ne.symm hba])
        dsimp only [g]
        rw [hp, mul_zero]
      · intro hnot; exact absurd ha₀ hnot
    · have hDx : D x = 0 := by by_contra hne; exact hx (hoff x hne)
      rw [hDx, Finset.sum_eq_zero]
      intro a ha
      have hne_fn : x ≠ fun _ ↦ a := fun heq ↦ hx ⟨a, ha, heq⟩
      obtain ⟨i, hi⟩ : ∃ i : ι, x i ≠ a := by
        by_contra hall; push Not at hall; exact hne_fn (funext hall)
      have hp : (∏ j : ι, (if x j = a then (1 : F) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      dsimp only [g]
      rw [hp, mul_zero]

/-- If `D : (ι → X) → F` over a field `F` is diagonal when restricted to `A : Finset X` on a
finite nontrivial mode set `ι`, any partition-rank bound `HasPartitionRankLe D r` satisfies
`A.card ≤ r`. -/
theorem HasPartitionRankLe.diag_finset_card_le {ι X F : Type*} [Fintype ι] [Nontrivial ι]
    [Field F] {A : Finset X} {D : (ι → X) → F} {r : ℕ}
    (hdiag : ∀ a ∈ A, D (fun _ ↦ a) ≠ 0)
    (hoff : ∀ x : ι → X, (∀ i, x i ∈ A) → D x ≠ 0 → ∃ a ∈ A, x = fun _ ↦ a)
    (hr : HasPartitionRankLe D r) : A.card ≤ r := by
  have hr' : HasPartitionRankLe (fun y : ι → {a : X // a ∈ A} ↦ D (fun i ↦ (y i).1)) r :=
    hr.comp (fun _ (a : {a : X // a ∈ A}) ↦ a.1)
  have hle : Fintype.card {a : X // a ∈ A} ≤ r := HasPartitionRankLe.diag_card_le
    (fun a ↦ hdiag a.1 a.2)
    (fun y hy ↦ by
      obtain ⟨a, ha, hy_eq⟩ := hoff (fun i ↦ (y i).1) (fun i ↦ (y i).2) hy
      exact ⟨⟨a, ha⟩, funext fun i ↦ Subtype.ext (congrFun hy_eq i)⟩) hr'
  simpa only [Fintype.card_coe] using hle

/-- If `D : (ι → X) → F` over a field `F` is diagonal when restricted to `A : Finset X` on a
finite nontrivial mode set `ι`, any slice-rank bound `HasSliceRankLe D r` obeys `A.card ≤ r`. -/
theorem HasSliceRankLe.diag_finset_card_le {ι X F : Type*} [Finite ι] [Nontrivial ι]
    [Field F] {A : Finset X} {D : (ι → X) → F} {r : ℕ}
    (hdiag : ∀ a ∈ A, D (fun _ ↦ a) ≠ 0)
    (hoff : ∀ x : ι → X, (∀ i, x i ∈ A) → D x ≠ 0 → ∃ a ∈ A, x = fun _ ↦ a)
    (hr : HasSliceRankLe D r) : A.card ≤ r := by
  have hι : Fintype ι := Fintype.ofFinite ι
  exact HasPartitionRankLe.diag_finset_card_le hdiag hoff
    (hr.hasPartitionRankLe Fintype.one_lt_card)

/-- On a finite carrier `X`, if `D : (ι → X) → F` over a field `F` is diagonal on `A : Finset X`,
then `A.card ≤ partitionRank D`. -/
theorem card_finset_le_partitionRank_of_diagonal {ι X F : Type*} [Fintype ι] [Nontrivial ι]
    [Finite X] [Field F] {A : Finset X} {D : (ι → X) → F}
    (hdiag : ∀ a ∈ A, D (fun _ ↦ a) ≠ 0)
    (hoff : ∀ x : ι → X, (∀ i, x i ∈ A) → D x ≠ 0 → ∃ a ∈ A, x = fun _ ↦ a) :
    A.card ≤ partitionRank D :=
  HasPartitionRankLe.diag_finset_card_le hdiag hoff
    (hasPartitionRankLe_partitionRank Fintype.one_lt_card D)

/-- On a finite carrier `X`, if `D : (ι → X) → F` over a field `F` is diagonal on `A : Finset X`,
then `A.card ≤ sliceRank D`. -/
theorem card_finset_le_sliceRank_of_diagonal {ι X F : Type*} [Finite ι] [Nontrivial ι]
    [Finite X] [Field F] {A : Finset X} {D : (ι → X) → F}
    (hdiag : ∀ a ∈ A, D (fun _ ↦ a) ≠ 0)
    (hoff : ∀ x : ι → X, (∀ i, x i ∈ A) → D x ≠ 0 → ∃ a ∈ A, x = fun _ ↦ a) :
    A.card ≤ sliceRank D :=
  HasSliceRankLe.diag_finset_card_le hdiag hoff (hasSliceRankLe_sliceRank D)

/-- Every tensor `D : (ι → X) → F` over a field `F` on a finite nontrivial mode set `ι` supported
precisely on the constant diagonal of `A : Finset X` satisfies `partitionRank D = A.card`. -/
theorem partitionRank_eq_card_finset_of_diagonal {ι X F : Type*} [Fintype ι] [Nontrivial ι]
    [Field F] {A : Finset X} {D : (ι → X) → F}
    (hdiag : ∀ a ∈ A, D (fun _ ↦ a) ≠ 0)
    (hoff : ∀ x : ι → X, D x ≠ 0 → ∃ a ∈ A, x = fun _ ↦ a) :
    partitionRank D = A.card := by
  have hpr : HasPartitionRankLe D A.card :=
    (hasSliceRankLe_card_finset hoff).hasPartitionRankLe Fintype.one_lt_card
  have hmem : HasPartitionRankLe D (partitionRank D) := by
    rw [partitionRank_def]
    exact Nat.sInf_mem (s := {k | HasPartitionRankLe D k}) ⟨A.card, hpr⟩
  exact le_antisymm hpr.partitionRank_le
    (HasPartitionRankLe.diag_finset_card_le hdiag (fun x _ hx ↦ hoff x hx) hmem)

/-- Every tensor `D : (ι → X) → F` over a field `F` on a finite nontrivial mode set `ι` supported
precisely on the constant diagonal of `A : Finset X` satisfies `sliceRank D = A.card`. -/
theorem sliceRank_eq_card_finset_of_diagonal {ι X F : Type*} [Finite ι] [Nontrivial ι]
    [Field F] {A : Finset X} {D : (ι → X) → F}
    (hdiag : ∀ a ∈ A, D (fun _ ↦ a) ≠ 0)
    (hoff : ∀ x : ι → X, D x ≠ 0 → ∃ a ∈ A, x = fun _ ↦ a) :
    sliceRank D = A.card := by
  have hsr : HasSliceRankLe D A.card := hasSliceRankLe_card_finset hoff
  have hmem : HasSliceRankLe D (sliceRank D) := by
    rw [sliceRank_def]
    exact Nat.sInf_mem (s := {k | HasSliceRankLe D k}) ⟨A.card, hsr⟩
  exact le_antisymm hsr.sliceRank_le
    (HasSliceRankLe.diag_finset_card_le hdiag (fun x _ hx ↦ hoff x hx) hmem)

end FinsetDiagonal

/-! ### 3. Concrete Four-Mode Diagonal Witnesses over `ZMod 3` -/

section Witnesses

private lemma diagFinFour_off (x : Fin 4 → Fin 2)
    (hx : (if ∀ i, x i = x 0 then (1 : ZMod 3) else 0) ≠ 0) : ∃ a : Fin 2, x = fun _ ↦ a := by
  by_cases hall : ∀ i, x i = x 0
  · exact ⟨x 0, funext hall⟩
  · simp [hall] at hx

/-- Positive witness: diagonal indicator on `Fin 4 → Fin 2` over `ZMod 3` has partition rank `2`.
-/
theorem partitionRank_diag_finFour_finTwo :
    partitionRank (fun x : Fin 4 → Fin 2 ↦ if ∀ i, x i = x 0 then (1 : ZMod 3) else 0) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using partitionRank_eq_card_of_diagonal
    (D := fun x : Fin 4 → Fin 2 ↦ if ∀ i, x i = x 0 then (1 : ZMod 3) else 0)
    (fun _ ↦ by simp) diagFinFour_off

/-- Positive witness: diagonal indicator on `Fin 4 → Fin 2` over `ZMod 3` has slice rank `2`. -/
theorem sliceRank_diag_finFour_finTwo :
    sliceRank (fun x : Fin 4 → Fin 2 ↦ if ∀ i, x i = x 0 then (1 : ZMod 3) else 0) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using sliceRank_eq_card_of_diagonal
    (D := fun x : Fin 4 → Fin 2 ↦ if ∀ i, x i = x 0 then (1 : ZMod 3) else 0)
    (fun _ ↦ by simp) diagFinFour_off

/-- Negative witness: diagonal indicator on `Fin 4 → Fin 2` (`ZMod 3`) has `partitionRank > 1`. -/
theorem not_hasPartitionRankLe_diag_finFour_finTwo_one :
    ¬ HasPartitionRankLe
      (fun x : Fin 4 → Fin 2 ↦ if ∀ i, x i = x 0 then (1 : ZMod 3) else 0) 1 := fun h ↦ by
  have hle := h.partitionRank_le
  rw [partitionRank_diag_finFour_finTwo] at hle
  omega

/-- Negative witness: diagonal indicator on `Fin 4 → Fin 2` over `ZMod 3` has `sliceRank > 1`. -/
theorem not_hasSliceRankLe_diag_finFour_finTwo_one :
    ¬ HasSliceRankLe
      (fun x : Fin 4 → Fin 2 ↦ if ∀ i, x i = x 0 then (1 : ZMod 3) else 0) 1 := fun h ↦ by
  have hle := h.sliceRank_le
  rw [sliceRank_diag_finFour_finTwo] at hle
  omega

end Witnesses

end Function
