module

public import PaperLib.Combinatorics.SetFamily.UpwardShift

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Weighted Subset/Co-Subset Sums and Extremal Ahlswede–Khachatrian Families

This module develops polynomial subset and co-subset weights on finite set families together with
the extremal Ahlswede–Khachatrian $t$-intersecting set families and their weight unimodality for
coordinate weight $w \ge 2$:

1. **Subset and co-subset polynomial weights**: defines `Finset.powCardSum w ℱ := ∑ A ∈ ℱ, w ^ #A`
   and `Finset.complPowCardSum w ℱ := ∑ A ∈ ℱ, w ^ (Fintype.card α - #A)`, proves monotonicity,
   insertion/erasure recurrences, complement duality (`complPowCardSum w ℱ = powCardSum w (ℱᶜˢ)`),
   invariance under `Finset.coordShift`, trace decompositions on `Fin (n + 1)`, and transport
   along embeddings and equivalences.
2. **Extremal Ahlswede–Khachatrian set families and unimodality**: defines
   `Finset.akSetFamily n t r` and `Finset.akWeightedOptRadius n w t`, proves $t$-intersection,
   derives the exact binomial weight formula `Finset.complPowCardSum_akSetFamily`, and establishes
   unimodality in the radius $r$ and the boundary evaluation at `n = (w + 1) * r + 1`,
   `t = (w - 1) * r + 1`.

## Main declarations

- `Finset.powCardSum`, `Finset.powCardSum_def`, `Finset.powCardSum_empty`,
  `Finset.powCardSum_mono`, `Finset.powCardSum_insert`, `Finset.powCardSum_erase_add`,
  `Finset.powCardSum_map`, `Finset.powCardSum_coordShift`, `Finset.powCardSum_eq_sum_finTrace`:
  polynomial subset weight API.
- `Finset.complPowCardSum`, `Finset.complPowCardSum_def`, `Finset.complPowCardSum_empty`,
  `Finset.complPowCardSum_mono`, `Finset.complPowCardSum_insert`,
  `Finset.complPowCardSum_erase_add`, `Finset.complPowCardSum_compls`, `Finset.powCardSum_compls`,
  `Finset.complPowCardSum_coordShift`, `Finset.complPowCardSum_equiv`,
  `Finset.complPowCardSum_eq_sum_finTrace`: polynomial co-subset weight API.
- `Finset.akSetFamily`, `Finset.akSetFamily_def`, `Finset.mem_akSetFamily`,
  `Finset.akSetFamily_zero_zero`, `Finset.isTIntersecting_akSetFamily`,
  `Finset.complPowCardSum_akSetFamily`: extremal $t$-intersecting families on `Fin n`.
- `Finset.akWeightedOptRadius`, `Finset.akWeightedOptRadius_def`,
  `Finset.add_two_mul_akWeightedOptRadius_le`, `Finset.akWeightedOptRadius_eq_zero_of_le_two`,
  `Finset.akWeightedOptRadius_boundary`, `Finset.complPowCardSum_akSetFamily_le_succ`,
  `Finset.complPowCardSum_akSetFamily_succ_le`,
  `Finset.complPowCardSum_akSetFamily_le_akWeightedOptRadius`,
  `Finset.complPowCardSum_akSetFamily_boundary_eq`: optimal radius and weight unimodality.
-/

public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Polynomial subset and co-subset weights -/

section WeightSums

variable {α : Type*}

/-- Subset polynomial weight `∑ A ∈ ℱ, w ^ #A` of a finite set family `ℱ`. -/
@[expose] def powCardSum (w : ℕ) (ℱ : Finset (Finset α)) : ℕ :=
  ∑ A ∈ ℱ, w ^ #A

/-- Definitional unfolding of `Finset.powCardSum`. -/
theorem powCardSum_def (w : ℕ) (ℱ : Finset (Finset α)) :
    powCardSum w ℱ = ∑ A ∈ ℱ, w ^ #A := rfl

/-- The subset polynomial weight of the empty family is `0`. -/
@[simp] theorem powCardSum_empty (w : ℕ) :
    powCardSum w (∅ : Finset (Finset α)) = 0 := by
  simp [powCardSum_def]

/-- Subset polynomial weight is monotone under family inclusion. -/
theorem powCardSum_mono {w : ℕ} {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    powCardSum w ℱ ≤ powCardSum w 𝒢 :=
  sum_le_sum_of_subset h

/-- Subset polynomial weight on `insert A ℱ` when `A ∉ ℱ`. -/
theorem powCardSum_insert {w : ℕ} [DecidableEq α] {A : Finset α} {ℱ : Finset (Finset α)}
    (hA : A ∉ ℱ) : powCardSum w (insert A ℱ) = w ^ #A + powCardSum w ℱ := by
  rw [powCardSum_def, sum_insert hA, powCardSum_def]

/-- Subset polynomial weight on `ℱ.erase A` when `A ∈ ℱ`. -/
theorem powCardSum_erase_add {w : ℕ} [DecidableEq α] {A : Finset α} {ℱ : Finset (Finset α)}
    (hA : A ∈ ℱ) : powCardSum w (ℱ.erase A) + w ^ #A = powCardSum w ℱ := by
  rw [powCardSum_def, powCardSum_def, sum_erase_add _ _ hA]

/-- Subset polynomial weight is preserved by mapping along an embedding. -/
theorem powCardSum_map {β : Type*} (w : ℕ) (f : α ↪ β) (ℱ : Finset (Finset α)) :
    powCardSum w (ℱ.map (Finset.mapEmbedding f).toEmbedding) = powCardSum w ℱ := by
  rw [powCardSum_def, powCardSum_def, sum_map]
  refine sum_congr rfl fun A _ ↦ ?_
  simp

private lemma card_insert_erase_eq' [DecidableEq α] {i j : α} {A : Finset α}
    (hi : i ∉ A) (hj : j ∈ A) : #(insert i (A.erase j)) = #A := by
  rw [card_insert_of_notMem (mt mem_of_mem_erase hi), card_erase_add_one hj]

private lemma insert_erase_inv' [DecidableEq α] {i j : α} {A : Finset α}
    (hi : i ∉ A) (hj : j ∈ A) : insert j ((insert i (A.erase j)).erase i) = A := by
  rw [erase_insert (mt mem_of_mem_erase hi), insert_erase hj]

private lemma coordShift_eq_union_movable' [DecidableEq α] (i j : α) (ℱ : Finset (Finset α)) :
    coordShift i j ℱ =
      ({A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}).image
          (fun A ↦ insert i (A.erase j)) ∪
        {A ∈ ℱ | ¬ (i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)} := by
  ext B; simp only [mem_coordShift, mem_union, mem_filter, mem_image]
  rw [or_comm]
  refine or_congr ⟨?_, ?_⟩ (and_congr_right fun _ ↦ by tauto)
  · rintro ⟨hBnot, hiB, hjB, hAℱ⟩
    have hij : i ≠ j := fun h ↦ hjB (h ▸ hiB)
    have hinv := insert_erase_inv' hjB hiB
    exact ⟨insert j (B.erase i),
      ⟨hAℱ, by simp [hij], mem_insert_self _ _, hinv.symm ▸ hBnot⟩, hinv⟩
  · rintro ⟨A, ⟨hAℱ, hiA, hjA, hBnot⟩, rfl⟩
    have hij : i ≠ j := fun h ↦ hiA (h ▸ hjA)
    exact ⟨hBnot, mem_insert_self _ _, by simp [hij.symm],
      (insert_erase_inv' hiA hjA).symm ▸ hAℱ⟩

private lemma sum_coordShift_eq' [DecidableEq α] (i j : α) (ℱ : Finset (Finset α))
    (f : Finset α → ℕ) :
    (∑ A ∈ coordShift i j ℱ, f A) =
      (∑ A ∈ {A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ},
        f (insert i (A.erase j))) +
        ∑ A ∈ {A ∈ ℱ | ¬ (i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)}, f A := by
  have hdisj : Disjoint
      (({A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}).image
        fun A ↦ insert i (A.erase j))
      {A ∈ ℱ | ¬ (i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)} := by
    rw [disjoint_left]; intro B himg hB
    rcases mem_image.mp himg with ⟨A, hA, rfl⟩
    exact (mem_filter.mp hA).2.2.2 (mem_filter.mp hB).1
  have hinj : Set.InjOn (fun A : Finset α ↦ insert i (A.erase j))
      ({A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ} : Finset (Finset α)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    rcases (mem_filter.mp hA₁).2 with ⟨hi₁, hj₁, _⟩
    rcases (mem_filter.mp hA₂).2 with ⟨hi₂, hj₂, _⟩
    change insert i (A₁.erase j) = insert i (A₂.erase j) at heq
    rw [← insert_erase_inv' hi₁ hj₁, ← insert_erase_inv' hi₂ hj₂, heq]
  rw [coordShift_eq_union_movable', sum_union hdisj, sum_image hinj]

/-- Subset polynomial weight is invariant under `Finset.coordShift`. -/
theorem powCardSum_coordShift [DecidableEq α] (w : ℕ) (i j : α) (ℱ : Finset (Finset α)) :
    powCardSum w (coordShift i j ℱ) = powCardSum w ℱ := by
  rw [powCardSum_def, powCardSum_def, sum_coordShift_eq',
    ← sum_filter_add_sum_filter_not ℱ
      (fun A ↦ i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)]
  congr 1
  refine sum_congr rfl fun A hA ↦ ?_
  rcases (mem_filter.mp hA).2 with ⟨hiA, hjA, _⟩
  rw [card_insert_erase_eq' hiA hjA]

private lemma map_preimage_castSucc_eq {n : ℕ} {A : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∉ A) :
    (A.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).map Fin.castSuccEmb = A := by
  ext x
  simp only [mem_map, mem_preimage, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    have hne : x ≠ Fin.last n := fun h ↦ hlast (h ▸ hx)
    exact ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩

private lemma insert_map_preimage_castSucc_eq {n : ℕ} {A : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∈ A) :
    insert (Fin.last n) (((A.erase (Fin.last n)).preimage Fin.castSucc
      (Fin.castSucc_injective n).injOn).map Fin.castSuccEmb) = A := by
  ext x
  simp only [mem_insert, mem_map, mem_preimage, mem_erase, Fin.castSuccEmb_apply]
  constructor
  · rintro (rfl | ⟨y, ⟨_, hy⟩, rfl⟩)
    · exact hlast
    · exact hy
  · intro hx
    by_cases hne : x = Fin.last n
    · exact Or.inl hne
    · exact Or.inr ⟨x.castPred hne, ⟨Fin.castSucc_ne_last _, by simpa using hx⟩,
        Fin.castSucc_castPred x hne⟩

private lemma sum_filter_notMem_last_eq {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1))))
    (f : Finset (Fin (n + 1)) → ℕ) (g : Finset (Fin n) → ℕ)
    (hfg : ∀ B : Finset (Fin n), f (B.map Fin.castSuccEmb) = g B) :
    ∑ A ∈ {A ∈ ℱ | Fin.last n ∉ A}, f A = ∑ B ∈ finTraceNotMemLast ℱ, g B := by
  refine sum_nbij' (fun A ↦ A.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
    (fun B ↦ B.map Fin.castSuccEmb) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter] at hA
    rw [mem_finTraceNotMemLast, map_preimage_castSucc_eq hA.2]
    exact hA.1
  · intro B hB
    rw [mem_finTraceNotMemLast] at hB
    exact mem_filter.mpr ⟨hB, by simp [Fin.castSucc_ne_last]⟩
  · intro A hA
    rw [mem_filter] at hA
    ext x
    simp only [mem_preimage, mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      have hne : x ≠ Fin.last n := fun h ↦ hA.2 (h ▸ hx)
      exact ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩
  · intro B _
    ext x; simp
  · intro A hA
    rw [mem_filter] at hA
    rw [← hfg, map_preimage_castSucc_eq hA.2]

private lemma sum_filter_mem_last_eq {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1))))
    (f : Finset (Fin (n + 1)) → ℕ) (g : Finset (Fin n) → ℕ)
    (hfg : ∀ B : Finset (Fin n), f (insert (Fin.last n) (B.map Fin.castSuccEmb)) = g B) :
    ∑ A ∈ {A ∈ ℱ | Fin.last n ∈ A}, f A = ∑ B ∈ finTraceMemLast ℱ, g B := by
  refine sum_nbij'
    (fun A ↦ (A.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
    (fun B ↦ insert (Fin.last n) (B.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter] at hA
    rw [mem_finTraceMemLast, insert_map_preimage_castSucc_eq hA.2]
    exact hA.1
  · intro B hB
    rw [mem_finTraceMemLast] at hB
    exact mem_filter.mpr ⟨hB, mem_insert_self _ _⟩
  · intro A hA
    rw [mem_filter] at hA
    ext x
    simp only [mem_insert, mem_map, mem_preimage, mem_erase, Fin.castSuccEmb_apply]
    constructor
    · rintro (rfl | ⟨y, ⟨_, hy⟩, rfl⟩)
      · exact hA.2
      · exact hy
    · intro hx
      by_cases hne : x = Fin.last n
      · exact Or.inl hne
      · exact Or.inr ⟨x.castPred hne, ⟨Fin.castSucc_ne_last _, by simpa using hx⟩,
          Fin.castSucc_castPred x hne⟩
  · intro B _
    ext x; simp [Fin.castSucc_ne_last]
  · intro A hA
    rw [mem_filter] at hA
    rw [← hfg, insert_map_preimage_castSucc_eq hA.2]

/-- Trace decomposition of `powCardSum` at coordinate `Fin.last n` on `Fin (n + 1)`. -/
theorem powCardSum_eq_sum_finTrace (w n : ℕ) (ℱ : Finset (Finset (Fin (n + 1)))) :
    powCardSum w ℱ =
      powCardSum w (finTraceNotMemLast ℱ) + w * powCardSum w (finTraceMemLast ℱ) := by
  rw [powCardSum_def, ← sum_filter_add_sum_filter_not ℱ (fun A ↦ Fin.last n ∈ A), add_comm]
  congr 1
  · exact sum_filter_notMem_last_eq ℱ (fun A ↦ w ^ #A) (fun B ↦ w ^ #B) (fun B ↦ by simp)
  · rw [powCardSum_def, mul_sum]
    refine sum_filter_mem_last_eq ℱ (fun A ↦ w ^ #A) (fun B ↦ w * w ^ #B) fun B ↦ ?_
    have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    rw [card_insert_of_notMem hnot, card_map, pow_succ']

/-- Co-subset polynomial weight `∑ A ∈ ℱ, w ^ (Fintype.card α - #A)` of a finite set family
`ℱ` on a finite type `α`. -/
@[expose] def complPowCardSum {α : Type*} [Fintype α] (w : ℕ)
    (ℱ : Finset (Finset α)) : ℕ :=
  ∑ A ∈ ℱ, w ^ (Fintype.card α - #A)

/-- Definitional unfolding of `Finset.complPowCardSum`. -/
theorem complPowCardSum_def {α : Type*} [Fintype α] (w : ℕ) (ℱ : Finset (Finset α)) :
    complPowCardSum w ℱ = ∑ A ∈ ℱ, w ^ (Fintype.card α - #A) := rfl

/-- The co-subset polynomial weight of the empty family is `0`. -/
@[simp] theorem complPowCardSum_empty [Fintype α] (w : ℕ) :
    complPowCardSum w (∅ : Finset (Finset α)) = 0 := by
  simp [complPowCardSum_def]

/-- Co-subset polynomial weight is monotone under family inclusion. -/
theorem complPowCardSum_mono [Fintype α] {w : ℕ} {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    complPowCardSum w ℱ ≤ complPowCardSum w 𝒢 :=
  sum_le_sum_of_subset h

/-- Co-subset polynomial weight on `insert A ℱ` when `A ∉ ℱ`. -/
theorem complPowCardSum_insert [Fintype α] [DecidableEq α] {A : Finset α}
    {ℱ : Finset (Finset α)} (hA : A ∉ ℱ) {w : ℕ} :
    complPowCardSum w (insert A ℱ) = w ^ (Fintype.card α - #A) + complPowCardSum w ℱ := by
  rw [complPowCardSum_def, sum_insert hA, complPowCardSum_def]

/-- Co-subset polynomial weight on `ℱ.erase A` when `A ∈ ℱ`. -/
theorem complPowCardSum_erase_add [Fintype α] [DecidableEq α] {A : Finset α}
    {ℱ : Finset (Finset α)} (hA : A ∈ ℱ) {w : ℕ} :
    complPowCardSum w (ℱ.erase A) + w ^ (Fintype.card α - #A) = complPowCardSum w ℱ := by
  rw [complPowCardSum_def, complPowCardSum_def, sum_erase_add _ _ hA]

/-- Duality between co-subset and subset polynomial weights under `compls`. -/
@[simp] theorem complPowCardSum_compls [Fintype α] [DecidableEq α] (w : ℕ)
    (ℱ : Finset (Finset α)) : complPowCardSum w (ℱᶜˢ) = powCardSum w ℱ := by
  rw [complPowCardSum_def, powCardSum_def]
  refine sum_nbij' compl compl (fun _ hA ↦ mem_compls.mp hA)
    (fun _ hB ↦ mem_compls.mpr (by simpa using hB))
    (fun A _ ↦ compl_compl A) (fun B _ ↦ compl_compl B) fun A _ ↦ ?_
  rw [card_compl]

/-- Duality between subset and co-subset polynomial weights under `compls`. -/
@[simp] theorem powCardSum_compls [Fintype α] [DecidableEq α] (w : ℕ)
    (ℱ : Finset (Finset α)) : powCardSum w (ℱᶜˢ) = complPowCardSum w ℱ := by
  have h := (complPowCardSum_compls w (ℱᶜˢ)).symm
  rwa [compls_compls] at h

/-- Co-subset polynomial weight is invariant under `Finset.coordShift`. -/
theorem complPowCardSum_coordShift [Fintype α] [DecidableEq α] (w : ℕ) (i j : α)
    (ℱ : Finset (Finset α)) :
    complPowCardSum w (coordShift i j ℱ) = complPowCardSum w ℱ := by
  rw [complPowCardSum_def, complPowCardSum_def, sum_coordShift_eq',
    ← sum_filter_add_sum_filter_not ℱ
      (fun A ↦ i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)]
  congr 1
  refine sum_congr rfl fun A hA ↦ ?_
  rcases (mem_filter.mp hA).2 with ⟨hiA, hjA, _⟩
  rw [card_insert_erase_eq' hiA hjA]

/-- Co-subset polynomial weight is preserved by mapping along an equivalence. -/
theorem complPowCardSum_equiv {β : Type*} [Fintype α] [Fintype β] (w : ℕ) (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    complPowCardSum w (ℱ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) =
      complPowCardSum w ℱ := by
  rw [complPowCardSum_def, complPowCardSum_def, sum_map, Fintype.card_congr e]
  refine sum_congr rfl fun A _ ↦ ?_
  simp

/-- Trace decomposition of `complPowCardSum` at coordinate `Fin.last n` on `Fin (n + 1)`. -/
theorem complPowCardSum_eq_sum_finTrace (w n : ℕ) (ℱ : Finset (Finset (Fin (n + 1)))) :
    complPowCardSum w ℱ =
      w * complPowCardSum w (finTraceNotMemLast ℱ) +
        complPowCardSum w (finTraceMemLast ℱ) := by
  rw [complPowCardSum_def, ← sum_filter_add_sum_filter_not ℱ (fun A ↦ Fin.last n ∈ A),
    add_comm]
  congr 1
  · rw [complPowCardSum_def, mul_sum]
    refine sum_filter_notMem_last_eq ℱ (fun A ↦ w ^ (Fintype.card (Fin (n + 1)) - #A))
      (fun B ↦ w * w ^ (Fintype.card (Fin n) - #B)) fun B ↦ ?_
    have hle : #B ≤ n := by simpa using card_le_univ B
    rw [card_map, Fintype.card_fin, Fintype.card_fin,
      show n + 1 - #B = (n - #B) + 1 by omega, pow_succ']
  · rw [complPowCardSum_def]
    refine sum_filter_mem_last_eq ℱ (fun A ↦ w ^ (Fintype.card (Fin (n + 1)) - #A))
      (fun B ↦ w ^ (Fintype.card (Fin n) - #B)) fun B ↦ ?_
    have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    rw [card_insert_of_notMem hnot, card_map, Fintype.card_fin, Fintype.card_fin]
    congr 1
    omega

end WeightSums

/-! ### 2. Extremal Ahlswede--Khachatrian set families and unimodality -/

section AKSetFamily

/-- The Ahlswede--Khachatrian `t`-intersecting set family `ℱ(n, t, r)` on `Fin n`, consisting
of all subsets containing at least `t + r` elements of the initial segment
`{0, ..., t + 2 * r - 1}` (intended for `t + 2 * r ≤ n`). -/
@[expose] def akSetFamily (n t r : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun A : Finset (Fin n) ↦
    t + r ≤ #(A ∩ finInitialSegment n (t + 2 * r))

/-- Definitional unfolding of `Finset.akSetFamily`. -/
theorem akSetFamily_def (n t r : ℕ) :
    akSetFamily n t r =
      univ.filter fun A : Finset (Fin n) ↦
        t + r ≤ #(A ∩ finInitialSegment n (t + 2 * r)) := rfl

/-- Membership characterization for `Finset.akSetFamily`. -/
@[simp] theorem mem_akSetFamily {n t r : ℕ} {A : Finset (Fin n)} :
    A ∈ akSetFamily n t r ↔ t + r ≤ #(A ∩ finInitialSegment n (t + 2 * r)) := by
  simp [akSetFamily_def]

/-- When `t = 0` and `r = 0`, `akSetFamily n 0 0` is the full power set `univ`. -/
@[simp] theorem akSetFamily_zero_zero (n : ℕ) :
    akSetFamily n 0 0 = (univ : Finset (Finset (Fin n))) := by
  ext A; simp

/-- Whenever `t + 2 * r ≤ n`, `akSetFamily n t r` is `t`-intersecting. -/
theorem isTIntersecting_akSetFamily {n t r : ℕ} (h : t + 2 * r ≤ n) :
    (akSetFamily n t r : Set (Finset (Fin n))).IsTIntersecting t := by
  rw [Set.isTIntersecting_iff]
  intro A hA B hB
  rw [mem_coe, mem_akSetFamily] at hA hB
  set S := finInitialSegment n (t + 2 * r)
  have hScard : #S = t + 2 * r := card_finInitialSegment_of_le h
  have hunion : #((A ∩ S) ∪ (B ∩ S)) ≤ t + 2 * r :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans_eq hScard
  have hid := card_inter_add_card_union (A ∩ S) (B ∩ S)
  have hinter : (A ∩ S) ∩ (B ∩ S) ⊆ A ∩ B :=
    inter_subset_inter inter_subset_left inter_subset_left
  have hle : #((A ∩ S) ∩ (B ∩ S)) ≤ #(A ∩ B) := card_le_card hinter
  omega

private lemma sum_pow_card_powerset_filter_le {α : Type*} (T : Finset α) (w r : ℕ) :
    ∑ C ∈ T.powerset.filter (fun C ↦ #C ≤ r), w ^ #C =
      ∑ j ∈ range (r + 1), (#T).choose j * w ^ j := by
  classical
  have hpart : T.powerset.filter (fun C ↦ #C ≤ r) = (range (r + 1)).biUnion T.powersetCard := by
    ext C
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨fun ⟨hCT, hCr⟩ ↦ ⟨#C, Nat.lt_succ_of_le hCr, hCT, rfl⟩,
      fun ⟨j, hj, hCT, hCj⟩ ↦ ⟨hCT, hCj ▸ Nat.le_of_lt_succ hj⟩⟩
  have hdisj : Set.PairwiseDisjoint (range (r + 1) : Set ℕ) T.powersetCard := by
    intro i _ j _ hij
    change Disjoint (T.powersetCard i) (T.powersetCard j)
    rw [disjoint_left]
    intro C hCi hCj
    rw [mem_powersetCard] at hCi hCj
    exact hij (hCi.2.symm.trans hCj.2)
  rw [hpart, sum_biUnion hdisj]
  refine sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ C ∈ T.powersetCard j, w ^ #C = ∑ _ ∈ T.powersetCard j, w ^ j :=
    sum_congr rfl fun C hC ↦ by rw [(mem_powersetCard.mp hC).2]
  rw [hconst, sum_const, nsmul_eq_mul, card_powersetCard]
  simp

private lemma sum_pow_card_powerset {α : Type*} (T : Finset α) (w : ℕ) :
    ∑ D ∈ T.powerset, w ^ #D = (w + 1) ^ #T := by
  classical
  have heq : T.powerset = T.powerset.filter (fun D ↦ #D ≤ #T) := by
    ext D
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h ↦ ⟨h, card_le_card h⟩, And.left⟩
  rw [heq, sum_pow_card_powerset_filter_le T w #T, add_pow w 1 #T]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Exact binomial weight formula for `akSetFamily n t r` whenever `t + 2 * r ≤ n`. -/
theorem complPowCardSum_akSetFamily (w : ℕ) {n t r : ℕ} (h : t + 2 * r ≤ n) :
    complPowCardSum w (akSetFamily n t r) =
      (w + 1) ^ (n - (t + 2 * r)) * ∑ j ∈ range (r + 1), (t + 2 * r).choose j * w ^ j := by
  rw [← powCardSum_compls, powCardSum_def]
  set S := finInitialSegment n (t + 2 * r)
  have hScard : #S = t + 2 * r := card_finInitialSegment_of_le h
  have hScCard : #Sᶜ = n - (t + 2 * r) := by rw [card_compl, Fintype.card_fin, hScard]
  have hcompl : (akSetFamily n t r)ᶜˢ = univ.filter fun B : Finset (Fin n) ↦ #(B ∩ S) ≤ r := by
    ext B
    simp only [mem_compls, mem_akSetFamily, mem_filter, mem_univ, true_and]
    change t + r ≤ #(Bᶜ ∩ S) ↔ #(B ∩ S) ≤ r
    have hsplit : #(Bᶜ ∩ S) + #(B ∩ S) = t + 2 * r := by
      have hid : S = (Bᶜ ∩ S) ∪ (B ∩ S) := by
        ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
      have hdisj : Disjoint (Bᶜ ∩ S) (B ∩ S) := by
        rw [disjoint_left]; intro x hx1 hx2
        exact (mem_compl.mp (mem_inter.mp hx1).1) (mem_inter.mp hx2).1
      rw [← card_union_of_disjoint hdisj, ← hid, hScard]
    omega
  have hbij : ∑ B ∈ univ.filter (fun B : Finset (Fin n) ↦ #(B ∩ S) ≤ r), w ^ #B =
      ∑ p ∈ (S.powerset.filter (fun C ↦ #C ≤ r)) ×ˢ (Sᶜ).powerset,
        w ^ #p.1 * w ^ #p.2 := by
    refine sum_nbij' (fun B ↦ (B ∩ S, B ∩ Sᶜ)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      rw [mem_filter] at hB
      simp only [mem_product, mem_filter, mem_powerset]
      exact ⟨⟨inter_subset_right, hB.2⟩, inter_subset_right⟩
    · intro p hp
      simp only [mem_product, mem_filter, mem_powerset] at hp
      have hinter : (p.1 ∪ p.2) ∩ S = p.1 := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxS⟩
          · exact hx1
          · exact False.elim ((mem_compl.mp (hp.2 hx2)) hxS)
        · exact fun hx ↦ ⟨Or.inl hx, hp.1.1 hx⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [hinter]
      exact hp.1.2
    · intro B _
      ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
    · intro p hp
      simp only [mem_product, mem_filter, mem_powerset] at hp
      ext x <;> simp only [mem_inter, mem_union, mem_compl]
      · constructor
        · rintro ⟨hx1 | hx2, hxS⟩
          · exact hx1
          · exact False.elim ((mem_compl.mp (hp.2 hx2)) hxS)
        · exact fun hx ↦ ⟨Or.inl hx, hp.1.1 hx⟩
      · constructor
        · rintro ⟨hx1 | hx2, hxnS⟩
          · exact False.elim (hxnS (hp.1.1 hx1))
          · exact hx2
        · exact fun hx ↦ ⟨Or.inr hx, mem_compl.mp (hp.2 hx)⟩
    · intro B _
      have hdisj : Disjoint (B ∩ S) (B ∩ Sᶜ) := by
        rw [disjoint_left]; intro x hx1 hx2
        exact (mem_compl.mp (mem_inter.mp hx2).2) (mem_inter.mp hx1).2
      have hun : (B ∩ S) ∪ (B ∩ Sᶜ) = B := by
        ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
      conv_lhs => rw [← hun, card_union_of_disjoint hdisj, pow_add]
  rw [hcompl, hbij, sum_product (f := fun p ↦ w ^ #p.1 * w ^ #p.2)]
  dsimp only
  rw [← sum_mul_sum, mul_comm, sum_pow_card_powerset_filter_le S w r,
    sum_pow_card_powerset Sᶜ w, hScard, hScCard]

/-- Optimal radius parameter `min ((n - t) / 2) ((t - 2) / (w - 1))` for the weighted
Ahlswede--Khachatrian theorem with coordinate weight `w`. -/
@[expose] def akWeightedOptRadius (n w t : ℕ) : ℕ :=
  min ((n - t) / 2) ((t - 2) / (w - 1))

/-- Definitional unfolding of `Finset.akWeightedOptRadius`. -/
theorem akWeightedOptRadius_def (n w t : ℕ) :
    akWeightedOptRadius n w t = min ((n - t) / 2) ((t - 2) / (w - 1)) := rfl

/-- When `t ≤ n`, the optimal radius satisfies `t + 2 * akWeightedOptRadius n w t ≤ n`. -/
theorem add_two_mul_akWeightedOptRadius_le {n w t : ℕ} (ht : t ≤ n) :
    t + 2 * akWeightedOptRadius n w t ≤ n := by
  have h : akWeightedOptRadius n w t ≤ (n - t) / 2 := min_le_left _ _
  omega

/-- Whenever `t ≤ 2`, `akWeightedOptRadius n w t = 0`. -/
@[simp] theorem akWeightedOptRadius_eq_zero_of_le_two (n w : ℕ) {t : ℕ} (ht : t ≤ 2) :
    akWeightedOptRadius n w t = 0 := by
  have h : t - 2 = 0 := by omega
  simp [akWeightedOptRadius_def, h]

/-- At the boundary `n = (w + 1) * r + 1`, `t = (w - 1) * r + 1` (`2 ≤ w`, `1 ≤ r`),
`akWeightedOptRadius n w t` equals `r - 1`. -/
theorem akWeightedOptRadius_boundary {w r : ℕ} (hw : 2 ≤ w) (hr : 1 ≤ r) :
    akWeightedOptRadius ((w + 1) * r + 1) w ((w - 1) * r + 1) = r - 1 := by
  rw [akWeightedOptRadius_def]
  have hn : ((w + 1) * r + 1 - ((w - 1) * r + 1)) / 2 = r := by
    have hdiff : (w + 1) * r + 1 - ((w - 1) * r + 1) = 2 * r := by
      have : (w - 1) * r + 2 * r = (w + 1) * r := by
        calc (w - 1) * r + 2 * r = (w - 1 + 2) * r := by ring
          _ = (w + 1) * r := by rw [show w - 1 + 2 = w + 1 by omega]
      omega
    rw [hdiff]
    omega
  have ht : ((w - 1) * r + 1 - 2) / (w - 1) = r - 1 := by
    have hw1 : 1 ≤ w - 1 := by omega
    have h1 : 1 ≤ (w - 1) * r := Nat.mul_pos hw1 hr
    have hrw : (w - 1) * r = (w - 1) * (r - 1) + (w - 1) := by
      calc (w - 1) * r = (w - 1) * (r - 1 + 1) := by rw [Nat.sub_add_cancel hr]
        _ = (w - 1) * (r - 1) + (w - 1) := by ring
    have hlo : (r - 1) * (w - 1) ≤ (w - 1) * r + 1 - 2 := by
      rw [Nat.mul_comm]
      omega
    have hhi : (w - 1) * r + 1 - 2 < r * (w - 1) := by
      calc (w - 1) * r + 1 - 2 < (w - 1) * r := by omega
        _ = r * (w - 1) := Nat.mul_comm _ _
    have hge := (Nat.le_div_iff_mul_le hw1).mpr hlo
    have hlt := (Nat.div_lt_iff_lt_mul hw1).mpr hhi
    omega
  rw [hn, ht]
  exact min_eq_right (Nat.sub_le r 1)

private def akBinomSum (w M R : ℕ) : ℕ :=
  ∑ j ∈ range (R + 1), M.choose j * w ^ j

private lemma akBinomSum_succ_add (w M R : ℕ) :
    akBinomSum w (M + 1) R + M.choose R * w ^ (R + 1) = (w + 1) * akBinomSum w M R := by
  have hL : akBinomSum w (M + 1) R =
      1 + ∑ j ∈ range R, (M.choose (j + 1) + M.choose j) * w ^ (j + 1) := by
    rw [akBinomSum, sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, mul_one, add_comm]
    congr 1
  have hsplit : ∑ j ∈ range R, (M.choose (j + 1) + M.choose j) * w ^ (j + 1) =
      (∑ j ∈ range R, M.choose (j + 1) * w ^ (j + 1)) +
        ∑ j ∈ range R, M.choose j * w ^ (j + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ add_mul _ _ _
  have h1 : 1 + ∑ j ∈ range R, M.choose (j + 1) * w ^ (j + 1) = akBinomSum w M R := by
    rw [akBinomSum, sum_range_succ']
    simp [add_comm]
  have h2 : (∑ j ∈ range R, M.choose j * w ^ (j + 1)) + M.choose R * w ^ (R + 1) =
      w * akBinomSum w M R := by
    rw [← sum_range_succ (fun j ↦ M.choose j * w ^ (j + 1)) R, akBinomSum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  calc akBinomSum w (M + 1) R + M.choose R * w ^ (R + 1)
      = (1 + ∑ j ∈ range R, M.choose (j + 1) * w ^ (j + 1)) +
          ((∑ j ∈ range R, M.choose j * w ^ (j + 1)) + M.choose R * w ^ (R + 1)) := by
        rw [hL, hsplit]; ring
    _ = akBinomSum w M R + w * akBinomSum w M R := by rw [h1, h2]
    _ = (w + 1) * akBinomSum w M R := by ring

private lemma akBinomSum_succ_succ (w M R : ℕ) :
    akBinomSum w (M + 1) (R + 1) =
      (w + 1) * akBinomSum w M R + M.choose (R + 1) * w ^ (R + 1) := by
  calc akBinomSum w (M + 1) (R + 1)
      = akBinomSum w (M + 1) R + (M + 1).choose (R + 1) * w ^ (R + 1) := by
        rw [akBinomSum, sum_range_succ, ← akBinomSum]
    _ = (akBinomSum w (M + 1) R + M.choose R * w ^ (R + 1)) +
          M.choose (R + 1) * w ^ (R + 1) := by
        rw [Nat.choose_succ_succ]; ring
    _ = (w + 1) * akBinomSum w M R + M.choose (R + 1) * w ^ (R + 1) := by
        rw [akBinomSum_succ_add]

private lemma akBinomSum_step_eq (w M r : ℕ) :
    akBinomSum w (M + 2) (r + 1) + w * M.choose r * w ^ (r + 1) =
      (w + 1) ^ 2 * akBinomSum w M r + M.choose (r + 1) * w ^ (r + 1) := by
  calc akBinomSum w (M + 2) (r + 1) + w * M.choose r * w ^ (r + 1)
      = ((w + 1) * akBinomSum w (M + 1) r + (M + 1).choose (r + 1) * w ^ (r + 1)) +
          w * M.choose r * w ^ (r + 1) := by
        rw [akBinomSum_succ_succ]
    _ = (w + 1) * (akBinomSum w (M + 1) r + M.choose r * w ^ (r + 1)) +
          M.choose (r + 1) * w ^ (r + 1) := by
        rw [Nat.choose_succ_succ]; ring
    _ = (w + 1) ^ 2 * akBinomSum w M r + M.choose (r + 1) * w ^ (r + 1) := by
        rw [akBinomSum_succ_add]; ring

private lemma akSetFamily_step_eq {w n t r : ℕ} (h : t + 2 * (r + 1) ≤ n) :
    complPowCardSum w (akSetFamily n t (r + 1)) +
        (w + 1) ^ (n - (t + 2 * (r + 1))) * (w * (t + 2 * r).choose r * w ^ (r + 1)) =
      complPowCardSum w (akSetFamily n t r) +
        (w + 1) ^ (n - (t + 2 * (r + 1))) * ((t + 2 * r).choose (r + 1) * w ^ (r + 1)) := by
  rw [complPowCardSum_akSetFamily w h,
    complPowCardSum_akSetFamily w (show t + 2 * r ≤ n by omega)]
  have hexp : n - (t + 2 * r) = (n - (t + 2 * (r + 1))) + 2 := by omega
  change (w + 1) ^ (n - (t + 2 * (r + 1))) * akBinomSum w (t + 2 * r + 2) (r + 1) +
      (w + 1) ^ (n - (t + 2 * (r + 1))) * (w * (t + 2 * r).choose r * w ^ (r + 1)) =
    (w + 1) ^ (n - (t + 2 * r)) * akBinomSum w (t + 2 * r) r +
      (w + 1) ^ (n - (t + 2 * (r + 1))) * ((t + 2 * r).choose (r + 1) * w ^ (r + 1))
  calc (w + 1) ^ (n - (t + 2 * (r + 1))) * akBinomSum w (t + 2 * r + 2) (r + 1) +
        (w + 1) ^ (n - (t + 2 * (r + 1))) * (w * (t + 2 * r).choose r * w ^ (r + 1))
      = (w + 1) ^ (n - (t + 2 * (r + 1))) *
          (akBinomSum w (t + 2 * r + 2) (r + 1) + w * (t + 2 * r).choose r * w ^ (r + 1)) := by
        ring
    _ = (w + 1) ^ (n - (t + 2 * (r + 1))) *
          ((w + 1) ^ 2 * akBinomSum w (t + 2 * r) r +
            (t + 2 * r).choose (r + 1) * w ^ (r + 1)) := by
        rw [akBinomSum_step_eq]
    _ = (w + 1) ^ (n - (t + 2 * r)) * akBinomSum w (t + 2 * r) r +
          (w + 1) ^ (n - (t + 2 * (r + 1))) *
            ((t + 2 * r).choose (r + 1) * w ^ (r + 1)) := by
        rw [hexp, pow_add]; ring

private lemma choose_mul_le_succ_choose_of_mul_le {w t r : ℕ}
    (hle : w * (r + 1) ≤ t + r) :
    w * (t + 2 * r).choose r ≤ (t + 2 * r).choose (r + 1) := by
  have hid := Nat.choose_succ_right_eq (t + 2 * r) r
  have hsub : t + 2 * r - r = t + r := by omega
  rw [hsub] at hid
  have hmul : w * (t + 2 * r).choose r * (r + 1) ≤
      (t + 2 * r).choose (r + 1) * (r + 1) := by
    rw [hid]
    calc w * (t + 2 * r).choose r * (r + 1) = (w * (r + 1)) * (t + 2 * r).choose r := by ring
      _ ≤ (t + r) * (t + 2 * r).choose r := Nat.mul_le_mul_right _ hle
      _ = (t + 2 * r).choose r * (t + r) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)

private lemma succ_choose_le_choose_mul_of_le_mul {w t r : ℕ}
    (hle : t + r ≤ w * (r + 1)) :
    (t + 2 * r).choose (r + 1) ≤ w * (t + 2 * r).choose r := by
  have hid := Nat.choose_succ_right_eq (t + 2 * r) r
  have hsub : t + 2 * r - r = t + r := by omega
  rw [hsub] at hid
  have hmul : (t + 2 * r).choose (r + 1) * (r + 1) ≤
      w * (t + 2 * r).choose r * (r + 1) := by
    rw [hid]
    calc (t + 2 * r).choose r * (t + r) = (t + r) * (t + 2 * r).choose r := by ring
      _ ≤ (w * (r + 1)) * (t + 2 * r).choose r := Nat.mul_le_mul_right _ hle
      _ = w * (t + 2 * r).choose r * (r + 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)

/-- Monotonicity step (increasing `r`): when `r < akWeightedOptRadius n w t` (`2 ≤ w`), adding
`1` to the radius does not decrease the co-subset weight of `akSetFamily`. -/
theorem complPowCardSum_akSetFamily_le_succ {w n t r : ℕ} (hw : 2 ≤ w)
    (h : t + 2 * (r + 1) ≤ n) (hr : (w - 1) * (r + 1) ≤ t - 1) :
    complPowCardSum w (akSetFamily n t r) ≤ complPowCardSum w (akSetFamily n t (r + 1)) := by
  have hpos : 1 ≤ (w - 1) * (r + 1) := Nat.mul_pos (by omega) (Nat.succ_pos r)
  have hmul : w * (r + 1) ≤ t + r := by
    have : w * (r + 1) = (w - 1) * (r + 1) + (r + 1) := by
      calc w * (r + 1) = (w - 1 + 1) * (r + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (w - 1) * (r + 1) + (r + 1) := by ring
    omega
  have hc := Nat.mul_le_mul_right (w ^ (r + 1)) (choose_mul_le_succ_choose_of_mul_le hmul)
  have hc' := Nat.mul_le_mul_left ((w + 1) ^ (n - (t + 2 * (r + 1)))) hc
  have hid := akSetFamily_step_eq (w := w) h
  omega

/-- Monotonicity step (decreasing `r`): when `t - 1 ≤ (w - 1) * (r + 1)`, increasing the radius
from `r` to `r + 1` does not increase the co-subset weight of `akSetFamily`. -/
theorem complPowCardSum_akSetFamily_succ_le {w n t r : ℕ} (hw : 2 ≤ w)
    (h : t + 2 * (r + 1) ≤ n) (hr : t - 1 ≤ (w - 1) * (r + 1)) :
    complPowCardSum w (akSetFamily n t (r + 1)) ≤ complPowCardSum w (akSetFamily n t r) := by
  have hmul : t + r ≤ w * (r + 1) := by
    have : w * (r + 1) = (w - 1) * (r + 1) + (r + 1) := by
      calc w * (r + 1) = (w - 1 + 1) * (r + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (w - 1) * (r + 1) + (r + 1) := by ring
    omega
  have hc := Nat.mul_le_mul_right (w ^ (r + 1)) (succ_choose_le_choose_mul_of_le_mul hmul)
  have hc' := Nat.mul_le_mul_left ((w + 1) ^ (n - (t + 2 * (r + 1)))) hc
  have hid := akSetFamily_step_eq (w := w) h
  omega

/-- Unimodality of `akSetFamily n t r`: for `2 ≤ w`, `1 ≤ t`, and `t + 2 * r ≤ n`, the
co-subset weight is maximized at `r* = akWeightedOptRadius n w t`. -/
theorem complPowCardSum_akSetFamily_le_akWeightedOptRadius {w n t r : ℕ} (hw : 2 ≤ w)
    (ht : 1 ≤ t) (h : t + 2 * r ≤ n) :
    complPowCardSum w (akSetFamily n t r) ≤
      complPowCardSum w (akSetFamily n t (akWeightedOptRadius n w t)) := by
  set rStar := akWeightedOptRadius n w t
  have hrStar_le : t + 2 * rStar ≤ n := add_two_mul_akWeightedOptRadius_le (by omega)
  have hrStar_div : rStar ≤ (t - 2) / (w - 1) := min_le_right _ _
  have hw1 : 0 < w - 1 := by omega
  rcases le_or_gt r rStar with hrle | hrgt
  · have hup : ∀ k : ℕ, k ≤ rStar →
        complPowCardSum w (akSetFamily n t r) ≤
          complPowCardSum w (akSetFamily n t (r + (k - r))) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rcases le_or_gt (k + 1) r with hkr | hkr
        · have h1 : k + 1 - r = 0 := by omega
          have h2 : k - r = 0 := by omega
          rw [h1]
          simpa only [h2] using ih (by omega)
        · have hkr' : r ≤ k := by omega
          have hadd : r + (k + 1 - r) = r + (k - r) + 1 := by omega
          rw [hadd]
          refine (ih (by omega)).trans (complPowCardSum_akSetFamily_le_succ hw (by omega) ?_)
          have hdiv : r + (k - r) + 1 ≤ (t - 2) / (w - 1) := by omega
          have hmul := (Nat.le_div_iff_mul_le hw1).mp hdiv
          rw [Nat.mul_comm] at hmul
          omega
    have hfin := hup rStar le_rfl
    rwa [show r + (rStar - r) = rStar by omega] at hfin
  · have hdown : ∀ d : ℕ, rStar + d ≤ r → t + 2 * (rStar + d) ≤ n →
        complPowCardSum w (akSetFamily n t (rStar + d)) ≤
          complPowCardSum w (akSetFamily n t rStar) := by
      intro d
      induction d with
      | zero => intro _ _; simp
      | succ d ih =>
        intro hdr hd
        rw [← Nat.add_assoc]
        refine (complPowCardSum_akSetFamily_succ_le hw (by omega) ?_).trans
          (ih (by omega) (by omega))
        rcases le_total ((n - t) / 2) ((t - 2) / (w - 1)) with hmin | hmin
        · have hrStar_eq : rStar = (n - t) / 2 := min_eq_left hmin
          omega
        · have hrStar_eq : rStar = (t - 2) / (w - 1) := min_eq_right hmin
          have hdiv_lt : (t - 2) / (w - 1) < rStar + d + 1 := by omega
          have hmul := (Nat.div_lt_iff_lt_mul hw1).mp hdiv_lt
          rw [Nat.mul_comm] at hmul
          omega
    have hfin := hdown (r - rStar) (by omega) (by rwa [Nat.add_sub_cancel' hrgt.le])
    rwa [Nat.add_sub_cancel' hrgt.le] at hfin

/-- At the boundary `n = (w + 1) * r + 1`, `t = (w - 1) * r + 1` (`2 ≤ w`, `1 ≤ r`), the
optimal Ahlswede--Khachatrian co-subset weight equals the `2r`-union binomial bound
`∑ j ∈ range (r + 1), n.choose j * w ^ j`. -/
theorem complPowCardSum_akSetFamily_boundary_eq {w r : ℕ} (hw : 2 ≤ w) (hr : 1 ≤ r) :
    complPowCardSum w (akSetFamily ((w + 1) * r + 1) ((w - 1) * r + 1)
        (akWeightedOptRadius ((w + 1) * r + 1) w ((w - 1) * r + 1))) =
      ∑ j ∈ range (r + 1), ((w + 1) * r + 1).choose j * w ^ j := by
  set n := (w + 1) * r + 1
  set t := (w - 1) * r + 1
  rw [akWeightedOptRadius_boundary hw hr]
  have hnt : t + 2 * r = n := by
    have : (w - 1) * r + 2 * r = (w + 1) * r := by
      calc (w - 1) * r + 2 * r = (w - 1 + 2) * r := by ring
        _ = (w + 1) * r := by rw [show w - 1 + 2 = w + 1 by omega]
    omega
  have hstep := akSetFamily_step_eq (w := w) (n := n) (t := t) (r := r - 1)
    (by rw [Nat.sub_add_cancel hr]; exact hnt.le)
  rw [Nat.sub_add_cancel hr] at hstep
  have heq_t : t + (r - 1) = w * r := by
    have : (w - 1) * r + r = w * r := by
      calc (w - 1) * r + r = (w - 1 + 1) * r := by ring
        _ = w * r := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hid := Nat.choose_succ_right_eq (t + 2 * (r - 1)) (r - 1)
  have hsub : t + 2 * (r - 1) - (r - 1) = t + (r - 1) := by omega
  rw [hsub, Nat.sub_add_cancel hr, heq_t] at hid
  have hcho : (t + 2 * (r - 1)).choose r = w * (t + 2 * (r - 1)).choose (r - 1) := by
    have hmul : (t + 2 * (r - 1)).choose r * r = (w * (t + 2 * (r - 1)).choose (r - 1)) * r := by
      rw [hid]; ring
    exact Nat.eq_of_mul_eq_mul_right hr hmul
  rw [hcho] at hstep
  have hzero : n - (t + 2 * r) = 0 := by omega
  have hlast : complPowCardSum w (akSetFamily n t r) =
      ∑ j ∈ range (r + 1), n.choose j * w ^ j := by
    rw [complPowCardSum_akSetFamily w hnt.le, hzero, pow_zero, one_mul, hnt]
  omega

end AKSetFamily

end Finset
