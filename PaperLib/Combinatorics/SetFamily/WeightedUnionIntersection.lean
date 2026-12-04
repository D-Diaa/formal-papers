module

public import PaperLib.Combinatorics.SetFamily.UnionCondition
public import PaperLib.Combinatorics.SetFamily.WeightedSetFamily

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Weighted Ahlswede--Khachatrian Intersection and $2r$-Union Theorems

This module proves the coupled weighted Ahlswede--Khachatrian $t$-intersection theorem and
weighted $2r$-union theorem for finite set families with coordinate weight `w ≥ 2`, on top of
the polynomial weights, extremal families `Finset.akSetFamily`, and unimodality results of
`PaperLib.Combinatorics.SetFamily.WeightedSetFamily`:

1. **Weighted $2r$-union theorem**: for every `2 ≤ w`, `r : ℕ`, and finite type `α` with
   `(w + 1) * r + 1 ≤ Fintype.card α`, any family `ℱ : Finset (Finset α)` satisfying
   `HasUnionProperty 2 (2 * r) ℱ` has subset weight at most
   `∑ j ∈ range (r + 1), (Fintype.card α).choose j * w ^ j`
   (`Finset.powCardSum_le_of_hasUnionProperty`).
2. **Weighted Ahlswede--Khachatrian $t$-intersection theorem**: for every `2 ≤ w`, `t ≤ n`,
   and any `t`-intersecting family `L : Finset (Finset (Fin n))`,
   `complPowCardSum w L ≤ complPowCardSum w (akSetFamily n t (akWeightedOptRadius n w t))`
   (`Finset.complPowCardSum_le_akSetFamily_of_isTIntersecting`), together with the explicit
   binomial-sum bound `Finset.complPowCardSum_le_of_isTIntersecting` over any `[Fintype α]`.
3. **Sharpness witnesses**: exhibits concrete `[Nontrivial]` witnesses on `Fin 7` separating
   `akSetFamily 7 4 0` from `akSetFamily 7 4 1` and verifying non-vacuity of `IsTIntersecting`
   and `HasUnionProperty`.

## Main declarations

- `Finset.powCardSum_le_of_hasUnionProperty`: weighted $2r$-union theorem for `2 ≤ w`.
- `Finset.complPowCardSum_le_akSetFamily_of_isTIntersecting`: weighted Ahlswede--Khachatrian
  $t$-intersection theorem on `Fin n` for `2 ≤ w`.
- `Finset.complPowCardSum_le_of_isTIntersecting`: explicit binomial-sum weighted
  Ahlswede--Khachatrian $t$-intersection theorem over any `[Fintype α]`.
- `Finset.exists_akSetFamily_witnesses_fin_seven`: concrete `[Nontrivial]` sharpness witness on
  `Fin 7`.
-/

public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Weighted $2r$-union and weighted Ahlswede--Khachatrian theorems -/

section WeightedTheorems

private lemma isUpperSet_coordShift {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : IsUpperSet (ℱ : Set (Finset α))) (i j : α) :
    IsUpperSet (coordShift i j ℱ : Set (Finset α)) := by
  rw [coe_isUpperSet_iff] at hℱ ⊢
  intro A B hA hAB
  by_cases hB : B ∈ ℱ
  · refine mem_coordShift.mpr (Or.inl ⟨hB, fun hiB hjB ↦ ?_⟩)
    have hiA : i ∉ A := fun hi ↦ hiB (hAB hi)
    rcases mem_coordShift.mp hA with ⟨hAℱ, hAshift⟩ | ⟨_, hiA', _⟩
    · by_cases hjA : j ∈ A
      · exact hℱ (hAshift hiA hjA) (insert_subset_insert i (erase_subset_erase j hAB))
      · refine hℱ hAℱ fun x hx ↦ mem_insert.mpr (Or.inr (mem_erase.mpr ?_))
        exact ⟨fun hxj ↦ hjA (hxj ▸ hx), hAB hx⟩
    · exact (hiA hiA').elim
  · have hAnot : A ∉ ℱ := fun hAℱ ↦ hB (hℱ hAℱ hAB)
    rcases mem_coordShift.mp hA with ⟨hAℱ, _⟩ | ⟨_, hiA, hjA, hAinv⟩
    · exact (hAnot hAℱ).elim
    · have hiB : i ∈ B := hAB hiA
      have hjB : j ∉ B := fun hj ↦ by
        have hsub : insert j (A.erase i) ⊆ B :=
          insert_subset_iff.mpr ⟨hj, (erase_subset i A).trans hAB⟩
        exact hB (hℱ hAinv hsub)
      refine mem_coordShift.mpr (Or.inr ⟨hB, hiB, hjB, hℱ hAinv ?_⟩)
      exact insert_subset_insert j (erase_subset_erase i hAB)

private lemma isCoordShiftReachable_powCardSum_eq {α : Type*} [LinearOrder α] (w : ℕ)
    {ℱ ℱ' : Finset (Finset α)} (h : IsCoordShiftReachable ℱ ℱ') :
    powCardSum w ℱ' = powCardSum w ℱ :=
  h.preserve (P := fun 𝒜 ↦ powCardSum w 𝒜 = powCardSum w ℱ) rfl
    fun _ ih i j _ ↦ (powCardSum_coordShift w i j _).trans ih

private lemma isCoordShiftReachable_complPowCardSum_eq {α : Type*} [LinearOrder α] [Fintype α]
    (w : ℕ) {ℱ ℱ' : Finset (Finset α)} (h : IsCoordShiftReachable ℱ ℱ') :
    complPowCardSum w ℱ' = complPowCardSum w ℱ :=
  h.preserve (P := fun 𝒜 ↦ complPowCardSum w 𝒜 = complPowCardSum w ℱ) rfl
    fun _ ih i j _ ↦ (complPowCardSum_coordShift w i j _).trans ih

private lemma hasUnionProperty_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s q : ℕ} {ℱ : Finset (Finset α)} (f : α ↪ β) (hℱ : HasUnionProperty s q ℱ) :
    HasUnionProperty s q (ℱ.map (Finset.mapEmbedding f).toEmbedding) := by
  rw [hasUnionProperty_iff] at hℱ ⊢
  intro e he
  have hpre : ∀ i : Fin s, ∃ A ∈ ℱ, A.map f = e i := fun i ↦ by
    simpa using mem_map.mp (he i)
  choose g hgmem hgeq using hpre
  have hun : univ.biUnion e = (univ.biUnion g).map f := by
    ext y
    simp only [mem_biUnion, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨i, hi⟩
      rw [← hgeq i, mem_map] at hi
      rcases hi with ⟨x, hxg, rfl⟩
      exact ⟨x, ⟨i, hxg⟩, rfl⟩
    · rintro ⟨x, ⟨i, hxg⟩, rfl⟩
      exact ⟨i, hgeq i ▸ mem_map_of_mem f hxg⟩
  rw [hun, card_map]
  exact hℱ g hgmem

private lemma isTIntersecting_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : ℕ} {ℱ : Finset (Finset α)} (f : α ↪ β)
    (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    ((ℱ.map (Finset.mapEmbedding f).toEmbedding : Finset (Finset β)) :
      Set (Finset β)).IsTIntersecting t := by
  rw [Set.isTIntersecting_iff] at hℱ ⊢
  intro X hX Y hY
  rcases mem_map.mp (mem_coe.mp hX) with ⟨A, hA, rfl⟩
  rcases mem_map.mp (mem_coe.mp hY) with ⟨B, hB, rfl⟩
  dsimp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  rw [← map_inter, card_map]
  exact hℱ hA hB

private lemma insert_map_preimage_castSucc_eq' {n : ℕ} {A : Finset (Fin (n + 1))}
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

private lemma insert_last_map_inter_insert_last_map {m : ℕ} (A B : Finset (Fin m)) :
    insert (Fin.last m) (A.map Fin.castSuccEmb) ∩
        insert (Fin.last m) (B.map Fin.castSuccEmb) =
      insert (Fin.last m) ((A ∩ B).map Fin.castSuccEmb) := by
  have hnot : Fin.last m ∉ A.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  rw [insert_inter_of_mem (mem_insert_self _ _), inter_insert_of_notMem hnot, ← map_inter]

private lemma insert_last_map_inter_map {m : ℕ} (A B : Finset (Fin m)) :
    insert (Fin.last m) (A.map Fin.castSuccEmb) ∩ B.map Fin.castSuccEmb =
      (A ∩ B).map Fin.castSuccEmb := by
  have hnot : Fin.last m ∉ B.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  rw [insert_inter_of_notMem hnot, ← map_inter]

private lemma map_inter_insert_last_map {m : ℕ} (A B : Finset (Fin m)) :
    A.map Fin.castSuccEmb ∩ insert (Fin.last m) (B.map Fin.castSuccEmb) =
      (A ∩ B).map Fin.castSuccEmb := by
  rw [inter_comm, insert_last_map_inter_map, inter_comm]

private lemma insert_castSucc_map_inter_insert_last_map {m : ℕ} {i : Fin m}
    (A B : Finset (Fin m)) (hiB : i ∉ B) :
    insert i.castSucc (A.map Fin.castSuccEmb) ∩
        insert (Fin.last m) (B.map Fin.castSuccEmb) =
      (A ∩ B).map Fin.castSuccEmb := by
  have hni : i.castSucc ∉ insert (Fin.last m) (B.map Fin.castSuccEmb) := by
    simp [Fin.castSucc_ne_last, hiB]
  have hnl : Fin.last m ∉ A.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  rw [insert_inter_of_notMem hni, inter_comm, insert_inter_of_notMem hnl, inter_comm, ← map_inter]

private def PropUnion (w n : ℕ) : Prop :=
  ∀ (r : ℕ) (ℱ : Finset (Finset (Fin n))),
    (w + 1) * r + 1 ≤ n → HasUnionProperty 2 (2 * r) ℱ →
      powCardSum w ℱ ≤ ∑ j ∈ range (r + 1), n.choose j * w ^ j

private def PropAK (w n : ℕ) : Prop :=
  ∀ (t : ℕ) (L : Finset (Finset (Fin n))),
    1 ≤ t → t ≤ n → (L : Set (Finset (Fin n))).IsTIntersecting t →
      complPowCardSum w L ≤ complPowCardSum w (akSetFamily n t (akWeightedOptRadius n w t))

private lemma pascal_binomSum_eq (w m r : ℕ) :
    ∑ j ∈ range (r + 1), (m + 1).choose j * w ^ j =
      (∑ j ∈ range (r + 1), m.choose j * w ^ j) +
        w * ∑ j ∈ range r, m.choose j * w ^ j := by
  have hL : ∑ j ∈ range (r + 1), (m + 1).choose j * w ^ j =
      1 + ∑ j ∈ range r, (m.choose j + m.choose (j + 1)) * w ^ (j + 1) := by
    rw [sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_succ_succ, add_comm]
  have hsplit : ∑ j ∈ range r, (m.choose j + m.choose (j + 1)) * w ^ (j + 1) =
      (∑ j ∈ range r, m.choose j * w ^ (j + 1)) +
        ∑ j ∈ range r, m.choose (j + 1) * w ^ (j + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ add_mul _ _ _
  have h1 : 1 + ∑ j ∈ range r, m.choose (j + 1) * w ^ (j + 1) =
      ∑ j ∈ range (r + 1), m.choose j * w ^ j := by
    rw [sum_range_succ']
    simp [add_comm]
  have h2 : ∑ j ∈ range r, m.choose j * w ^ (j + 1) =
      w * ∑ j ∈ range r, m.choose j * w ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  rw [hL, hsplit, add_comm (∑ j ∈ range r, m.choose j * w ^ (j + 1)), ← add_assoc, h1, h2]

private lemma propUnion_step {w m r : ℕ} (hw : 2 ≤ w) (hUm : PropUnion w m)
    (hr : 1 ≤ r) (hm : (w + 1) * r + 1 ≤ m)
    {ℱ : Finset (Finset (Fin (m + 1)))} (hℱ : HasUnionProperty 2 (2 * r) ℱ) :
    powCardSum w ℱ ≤ ∑ j ∈ range (r + 1), (m + 1).choose j * w ^ j := by
  obtain ⟨ℱ', hreach, hlc, hℱ', _, _⟩ :=
    exists_isCoordShiftReachable_isLeftCompressed_of_invariant (P := HasUnionProperty 2 (2 * r))
      hℱ fun _ ih i j _ ↦ ih.coordShift
  rw [← isCoordShiftReachable_powCardSum_eq w hreach, powCardSum_eq_sum_finTrace]
  have h0 : HasUnionProperty 2 (2 * r) (finTraceNotMemLast ℱ') := by
    rw [hasUnionProperty_two_iff] at hℱ' ⊢
    intro A hA B hB
    rw [mem_finTraceNotMemLast] at hA hB
    have hcard := hℱ' hA hB
    rwa [← map_union, card_map] at hcard
  have h1 : HasUnionProperty 2 (2 * (r - 1)) (finTraceMemLast ℱ') := by
    rw [hasUnionProperty_two_iff] at hℱ' ⊢
    intro A hA B hB
    rw [mem_finTraceMemLast] at hA hB
    have hle : #(A ∪ B) + 1 ≤ 2 * r := by
      have hcard := hℱ' hA hB
      have hun : insert (Fin.last m) (A.map Fin.castSuccEmb) ∪
          insert (Fin.last m) (B.map Fin.castSuccEmb) =
          insert (Fin.last m) ((A ∪ B).map Fin.castSuccEmb) := by
        rw [insert_union, union_insert, insert_idem, ← map_union]
      have hnot : Fin.last m ∉ (A ∪ B).map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      rwa [hun, card_insert_of_notMem hnot, card_map] at hcard
    by_contra hgt
    have heq : #(A ∪ B) = 2 * r - 1 := by omega
    have hlt_m : #(A ∪ B) < m := by
      have : 2 * r ≤ (w + 1) * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hne : A ∪ B ≠ (univ : Finset (Fin m)) := fun htop ↦ by
      rw [htop, card_univ, Fintype.card_fin] at hlt_m
      exact hlt_m.false
    have ⟨i, hi⟩ : ∃ i : Fin m, i ∉ A ∪ B := by
      by_contra hnone
      push Not at hnone
      exact hne (eq_univ_iff_forall.mpr hnone)
    have hiA : i ∉ A := fun hmem ↦ hi (mem_union_left B hmem)
    have hiB : i ∉ B := fun hmem ↦ hi (mem_union_right A hmem)
    have hA' : insert i.castSucc (A.map Fin.castSuccEmb) ∈ ℱ' := by
      have hlt : i.castSucc < Fin.last m := Fin.castSucc_lt_last i
      have hni : i.castSucc ∉ insert (Fin.last m) (A.map Fin.castSuccEmb) := by
        simp [Fin.castSucc_ne_last, hiA]
      have hmem : insert i.castSucc
          ((insert (Fin.last m) (A.map Fin.castSuccEmb)).erase (Fin.last m)) ∈ ℱ' :=
        hlc.insert_erase_mem hlt hA (mem_insert_self _ _) hni
      have hnotA : Fin.last m ∉ A.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      rwa [erase_insert hnotA] at hmem
    have hcard' := hℱ' hA' hB
    have hun' : insert i.castSucc (A.map Fin.castSuccEmb) ∪
        insert (Fin.last m) (B.map Fin.castSuccEmb) =
        insert (Fin.last m) (insert i.castSucc ((A ∪ B).map Fin.castSuccEmb)) := by
      rw [insert_union, union_insert, insert_comm, ← map_union]
    have hnot1 : i.castSucc ∉ (A ∪ B).map Fin.castSuccEmb := by simp [hiA, hiB]
    have hnot2 : Fin.last m ∉ insert i.castSucc ((A ∪ B).map Fin.castSuccEmb) := by
      simp [Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last i)]
    rw [hun', card_insert_of_notMem hnot2, card_insert_of_notMem hnot1, card_map] at hcard'
    omega
  have hm1 : (w + 1) * (r - 1) + 1 ≤ m := by
    have : (w + 1) * (r - 1) ≤ (w + 1) * r := Nat.mul_le_mul_left _ (Nat.sub_le r 1)
    omega
  have hb0 := hUm r (finTraceNotMemLast ℱ') hm h0
  have hb1 := hUm (r - 1) (finTraceMemLast ℱ') hm1 h1
  rw [Nat.sub_add_cancel hr] at hb1
  rw [pascal_binomSum_eq w m r]
  exact Nat.add_le_add hb0 (Nat.mul_le_mul_left w hb1)

private lemma map_castSuccEmb_injective (m : ℕ) :
    Function.Injective (fun A : Finset (Fin m) ↦ A.map Fin.castSuccEmb) :=
  fun _ _ h ↦ Finset.map_injective Fin.castSuccEmb h

private lemma insert_last_map_castSuccEmb_injective (m : ℕ) :
    Function.Injective (fun A : Finset (Fin m) ↦ insert (Fin.last m) (A.map Fin.castSuccEmb)) := by
  intro A B h
  have h1 : (insert (Fin.last m) (A.map Fin.castSuccEmb)).erase (Fin.last m) =
      (insert (Fin.last m) (B.map Fin.castSuccEmb)).erase (Fin.last m) :=
    congrArg (fun S : Finset (Fin (m + 1)) ↦ S.erase (Fin.last m)) h
  have hA : Fin.last m ∉ A.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  have hB : Fin.last m ∉ B.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  rw [erase_insert hA, erase_insert hB] at h1
  exact map_castSuccEmb_injective m h1

private def swapLast {m : ℕ} (L' : Finset (Finset (Fin (m + 1))))
    (P Q : Finset (Finset (Fin m))) : Finset (Finset (Fin (m + 1))) :=
  (L' \ P.image fun A ↦ insert (Fin.last m) (A.map Fin.castSuccEmb)) ∪
    Q.image fun B ↦ B.map Fin.castSuccEmb

private lemma complPowCardSum_swapLast {m w : ℕ} {L' : Finset (Finset (Fin (m + 1)))}
    {P Q : Finset (Finset (Fin m))}
    (hP : P ⊆ finTraceMemLast L') (hQ : Disjoint Q (finTraceNotMemLast L')) :
    complPowCardSum w (swapLast L' P Q) + ∑ A ∈ P, w ^ (m - #A) =
      complPowCardSum w L' + ∑ B ∈ Q, w ^ (m + 1 - #B) := by
  have hPsub : P.image (fun A ↦ insert (Fin.last m) (A.map Fin.castSuccEmb)) ⊆ L' := by
    intro X hX
    rcases mem_image.mp hX with ⟨A, hA, rfl⟩
    exact mem_finTraceMemLast.mp (hP hA)
  have hQdisj : Disjoint (L' \ P.image fun A ↦ insert (Fin.last m) (A.map Fin.castSuccEmb))
      (Q.image fun B ↦ B.map Fin.castSuccEmb) := by
    rw [disjoint_left]
    intro X hXL hXQ
    rcases mem_image.mp hXQ with ⟨B, hB, rfl⟩
    exact (disjoint_left.mp hQ hB) (mem_finTraceNotMemLast.mpr (sdiff_subset hXL))
  rw [swapLast, complPowCardSum_def, sum_union hQdisj,
    sum_image fun _ _ _ _ h ↦ map_castSuccEmb_injective m h]
  have hsdiff :
      ∑ X ∈ L' \ P.image (fun A ↦ insert (Fin.last m) (A.map Fin.castSuccEmb)),
          w ^ (Fintype.card (Fin (m + 1)) - #X) +
        ∑ A ∈ P, w ^ (m - #A) = complPowCardSum w L' := by
    have hPeq :
        ∑ X ∈ P.image (fun A ↦ insert (Fin.last m) (A.map Fin.castSuccEmb)),
            w ^ (Fintype.card (Fin (m + 1)) - #X) =
          ∑ A ∈ P, w ^ (m - #A) := by
      rw [sum_image fun _ _ _ _ h ↦ insert_last_map_castSuccEmb_injective m h]
      refine sum_congr rfl fun A _ ↦ ?_
      have hnot : Fin.last m ∉ A.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      rw [card_insert_of_notMem hnot, card_map, Fintype.card_fin]
      congr 1; omega
    rw [← hPeq, sum_sdiff hPsub, complPowCardSum_def]
  have hQeq :
      ∑ B ∈ Q, w ^ (Fintype.card (Fin (m + 1)) - #(B.map Fin.castSuccEmb)) =
        ∑ B ∈ Q, w ^ (m + 1 - #B) :=
    sum_congr rfl fun B _ ↦ by rw [card_map, Fintype.card_fin]
  rw [hQeq, add_right_comm, hsdiff]

private lemma isTIntersecting_swapLast {m t : ℕ} {L' : Finset (Finset (Fin (m + 1)))}
    {P Q : Finset (Finset (Fin m))}
    (hL' : (L' : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    (hQsub : Q ⊆ finTraceMemLast L')
    (hQQ : ∀ ⦃B₁⦄, B₁ ∈ Q → ∀ ⦃B₂⦄, B₂ ∈ Q → t ≤ #(B₁ ∩ B₂))
    (hQP : ∀ ⦃B⦄, B ∈ Q → ∀ ⦃A⦄, A ∈ finTraceMemLast L' \ P → t ≤ #(B ∩ A)) :
    ((swapLast L' P Q : Finset (Finset (Fin (m + 1)))) :
      Set (Finset (Fin (m + 1)))).IsTIntersecting t := by
  rw [Set.isTIntersecting_iff] at hL' ⊢
  have hcross : ∀ {B} (hB : B ∈ Q) {Y} (hY : Y ∈ L' \
      P.image fun A ↦ insert (Fin.last m) (A.map Fin.castSuccEmb)),
      t ≤ #(B.map Fin.castSuccEmb ∩ Y) := by
    intro B hB Y hY
    rcases mem_sdiff.mp hY with ⟨hYL', hYP⟩
    by_cases hlast : Fin.last m ∈ Y
    · set A := (Y.erase (Fin.last m)).preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      have hYA : insert (Fin.last m) (A.map Fin.castSuccEmb) = Y :=
        insert_map_preimage_castSucc_eq' hlast
      have hA1 : A ∈ finTraceMemLast L' := mem_finTraceMemLast.mpr (hYA.symm ▸ hYL')
      have hAnP : A ∉ P := fun hAP ↦ hYP (mem_image.mpr ⟨A, hAP, hYA⟩)
      have hBA := hQP hB (mem_sdiff.mpr ⟨hA1, hAnP⟩)
      rw [← hYA, map_inter_insert_last_map, card_map]
      exact hBA
    · have hBmem : insert (Fin.last m) (B.map Fin.castSuccEmb) ∈ L' :=
        mem_finTraceMemLast.mp (hQsub hB)
      rw [← insert_inter_of_notMem hlast]
      exact hL' (mem_coe.mpr hBmem) (mem_coe.mpr hYL')
  intro X hX Y hY
  rw [mem_coe, swapLast, mem_union] at hX hY
  rcases hX with hXL | hXQ <;> rcases hY with hYL | hYQ
  · exact hL' (mem_coe.mpr (sdiff_subset hXL)) (mem_coe.mpr (sdiff_subset hYL))
  · rcases mem_image.mp hYQ with ⟨B, hB, rfl⟩
    rw [inter_comm]
    exact hcross hB hXL
  · rcases mem_image.mp hXQ with ⟨B, hB, rfl⟩
    exact hcross hB hYL
  · rcases mem_image.mp hXQ with ⟨B₁, hB₁, rfl⟩
    rcases mem_image.mp hYQ with ⟨B₂, hB₂, rfl⟩
    rw [← map_inter, card_map]
    exact hQQ hB₁ hB₂

private lemma finTraceMemLast_swapLast_eq_finTraceNotMemLast {m : ℕ}
    {L' : Finset (Finset (Fin (m + 1)))} {P Q : Finset (Finset (Fin m))}
    (hsub : finTraceNotMemLast L' ⊆ finTraceMemLast L')
    (hPQ : P ∪ Q = finTraceMemLast L' \ finTraceNotMemLast L')
    (hdisj : Disjoint P Q) :
    finTraceMemLast (swapLast L' P Q) = finTraceNotMemLast (swapLast L' P Q) := by
  ext A
  have hnot1 : insert (Fin.last m) (A.map Fin.castSuccEmb) ∉
      Q.image fun B ↦ B.map Fin.castSuccEmb := by
    intro hmem
    rcases mem_image.mp hmem with ⟨B, _, hB⟩
    have hin : Fin.last m ∈ B.map Fin.castSuccEmb := hB ▸ mem_insert_self _ _
    simp [Fin.castSucc_ne_last] at hin
  have hnot2 : A.map Fin.castSuccEmb ∉
      P.image fun C ↦ insert (Fin.last m) (C.map Fin.castSuccEmb) := by
    intro hmem
    rcases mem_image.mp hmem with ⟨C, _, hC⟩
    have hin : Fin.last m ∈ A.map Fin.castSuccEmb := hC ▸ mem_insert_self _ _
    simp [Fin.castSucc_ne_last] at hin
  have hmemP : insert (Fin.last m) (A.map Fin.castSuccEmb) ∈
      (P.image fun C ↦ insert (Fin.last m) (C.map Fin.castSuccEmb)) ↔ A ∈ P := by
    constructor
    · intro hmem
      rcases mem_image.mp hmem with ⟨C, hC, hCA⟩
      rwa [← insert_last_map_castSuccEmb_injective m hCA]
    · intro hA
      exact mem_image.mpr ⟨A, hA, rfl⟩
  have hmemQ : A.map Fin.castSuccEmb ∈ (Q.image fun B ↦ B.map Fin.castSuccEmb) ↔ A ∈ Q := by
    constructor
    · intro hmem
      rcases mem_image.mp hmem with ⟨B, hB, hBA⟩
      rwa [← map_castSuccEmb_injective m hBA]
    · intro hA
      exact mem_image.mpr ⟨A, hA, rfl⟩
  rw [mem_finTraceMemLast, mem_finTraceNotMemLast, swapLast, mem_union, mem_union,
    mem_sdiff, mem_sdiff, hmemP, hmemQ, ← mem_finTraceMemLast, ← mem_finTraceNotMemLast]
  simp only [hnot1, hnot2, or_false, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hAmem, hAnP⟩
    by_cases hA0 : A ∈ finTraceNotMemLast L'
    · exact Or.inl hA0
    · have hAR : A ∈ finTraceMemLast L' \ finTraceNotMemLast L' := mem_sdiff.mpr ⟨hAmem, hA0⟩
      rw [← hPQ, mem_union] at hAR
      exact Or.inr (hAR.resolve_left hAnP)
  · rintro (hA0 | hAQ)
    · refine ⟨hsub hA0, fun hAP ↦ ?_⟩
      have hAR : A ∈ P ∪ Q := mem_union_left Q hAP
      rw [hPQ, mem_sdiff] at hAR
      exact hAR.2 hA0
    · have hAR : A ∈ P ∪ Q := mem_union_right P hAQ
      rw [hPQ, mem_sdiff] at hAR
      exact ⟨hAR.1, disjoint_right.mp hdisj hAQ⟩

private lemma isTIntersecting_finTraceNotMemLast {m t : ℕ}
    {L' : Finset (Finset (Fin (m + 1)))}
    (hL' : (L' : Set (Finset (Fin (m + 1)))).IsTIntersecting t) :
    ((finTraceNotMemLast L' : Finset (Finset (Fin m))) : Set (Finset (Fin m))).IsTIntersecting
      t := by
  rw [Set.isTIntersecting_iff] at hL' ⊢
  intro A hA B hB
  rw [mem_coe, mem_finTraceNotMemLast] at hA hB
  have hcard := hL' (mem_coe.mpr hA) (mem_coe.mpr hB)
  rwa [← map_inter, card_map] at hcard

private lemma propAK_of_trace_eq {w m t : ℕ} (hw : 2 ≤ w) (hAKm : PropAK w m)
    (ht1 : 1 ≤ t) (htm : t ≤ m) {ℱ : Finset (Finset (Fin (m + 1)))}
    (hℱ : (ℱ : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    (htrace : finTraceMemLast ℱ = finTraceNotMemLast ℱ) :
    complPowCardSum w ℱ ≤
      complPowCardSum w (akSetFamily (m + 1) t (akWeightedOptRadius (m + 1) w t)) := by
  have h0 : complPowCardSum w (finTraceNotMemLast ℱ) ≤
      complPowCardSum w (akSetFamily m t (akWeightedOptRadius m w t)) :=
    hAKm t (finTraceNotMemLast ℱ) ht1 htm (isTIntersecting_finTraceNotMemLast hℱ)
  have hr : t + 2 * akWeightedOptRadius m w t ≤ m := add_two_mul_akWeightedOptRadius_le htm
  have hmul : (w + 1) * complPowCardSum w (akSetFamily m t (akWeightedOptRadius m w t)) =
      complPowCardSum w (akSetFamily (m + 1) t (akWeightedOptRadius m w t)) := by
    rw [complPowCardSum_akSetFamily w hr, complPowCardSum_akSetFamily w (by omega),
      show m + 1 - (t + 2 * akWeightedOptRadius m w t) =
        m - (t + 2 * akWeightedOptRadius m w t) + 1 by omega, pow_succ']
    ring
  calc complPowCardSum w ℱ
      = w * complPowCardSum w (finTraceNotMemLast ℱ) +
          complPowCardSum w (finTraceMemLast ℱ) := complPowCardSum_eq_sum_finTrace w m ℱ
    _ = (w + 1) * complPowCardSum w (finTraceNotMemLast ℱ) := by rw [htrace]; ring
    _ ≤ (w + 1) * complPowCardSum w (akSetFamily m t (akWeightedOptRadius m w t)) :=
        Nat.mul_le_mul_left (w + 1) h0
    _ = complPowCardSum w (akSetFamily (m + 1) t (akWeightedOptRadius m w t)) := hmul
    _ ≤ complPowCardSum w (akSetFamily (m + 1) t (akWeightedOptRadius (m + 1) w t)) :=
        complPowCardSum_akSetFamily_le_akWeightedOptRadius hw ht1 (by omega)

private lemma card_ge_of_mem_finTraceMemLast {m t : ℕ} {L' : Finset (Finset (Fin (m + 1)))}
    (htm : t ≤ m) (hL' : (L' : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    (hlc : IsLeftCompressed L') {A : Finset (Fin m)} (hA : A ∈ finTraceMemLast L') :
    t ≤ #A := by
  by_contra hlt
  have hlt_m : #A < m := by omega
  have hne : A ≠ (univ : Finset (Fin m)) := fun htop ↦ by
    rw [htop, card_univ, Fintype.card_fin] at hlt_m
    exact hlt_m.false
  have ⟨i, hiA⟩ : ∃ i : Fin m, i ∉ A := by
    by_contra hnone; push Not at hnone; exact hne (eq_univ_iff_forall.mpr hnone)
  rw [mem_finTraceMemLast] at hA
  have hA' : insert i.castSucc (A.map Fin.castSuccEmb) ∈ L' := by
    have hni : i.castSucc ∉ insert (Fin.last m) (A.map Fin.castSuccEmb) := by
      simp [Fin.castSucc_ne_last, hiA]
    have hmem := hlc.insert_erase_mem (Fin.castSucc_lt_last i) hA (mem_insert_self _ _) hni
    have hnot : Fin.last m ∉ A.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    rwa [erase_insert hnot] at hmem
  have hinter : insert i.castSucc (A.map Fin.castSuccEmb) ∩
      insert (Fin.last m) (A.map Fin.castSuccEmb) = A.map Fin.castSuccEmb := by
    rw [insert_castSucc_map_inter_insert_last_map A A hiA, inter_self]
  rw [Set.isTIntersecting_iff] at hL'
  have hc := hL' (mem_coe.mpr hA') (mem_coe.mpr hA)
  rw [hinter, card_map] at hc
  omega

private lemma union_eq_univ_of_inter_card_eq_sub_one {m t : ℕ}
    {L' : Finset (Finset (Fin (m + 1)))}
    (ht1 : 1 ≤ t) (hL' : (L' : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    (hlc : IsLeftCompressed L') {A B : Finset (Fin m)}
    (hA : A ∈ finTraceMemLast L') (hB : B ∈ finTraceMemLast L')
    (hinter : #(A ∩ B) = t - 1) : A ∪ B = univ := by
  by_contra hne
  have ⟨i, hi⟩ : ∃ i : Fin m, i ∉ A ∪ B := by
    by_contra hnone; push Not at hnone; exact hne (eq_univ_iff_forall.mpr hnone)
  have hiA : i ∉ A := fun hm ↦ hi (mem_union_left B hm)
  have hiB : i ∉ B := fun hm ↦ hi (mem_union_right A hm)
  rw [mem_finTraceMemLast] at hA hB
  have hA' : insert i.castSucc (A.map Fin.castSuccEmb) ∈ L' := by
    have hni : i.castSucc ∉ insert (Fin.last m) (A.map Fin.castSuccEmb) := by
      simp [Fin.castSucc_ne_last, hiA]
    have hmem := hlc.insert_erase_mem (Fin.castSucc_lt_last i) hA (mem_insert_self _ _) hni
    have hnot : Fin.last m ∉ A.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    rwa [erase_insert hnot] at hmem
  rw [Set.isTIntersecting_iff] at hL'
  have hc := hL' (mem_coe.mpr hA') (mem_coe.mpr hB)
  rw [insert_castSucc_map_inter_insert_last_map A B hiB, card_map, hinter] at hc
  omega

private lemma inter_card_ge_sub_one_of_mem_finTraceMemLast {m t : ℕ}
    {L' : Finset (Finset (Fin (m + 1)))}
    (hL' : (L' : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    {A B : Finset (Fin m)} (hA : A ∈ finTraceMemLast L') (hB : B ∈ finTraceMemLast L') :
    t ≤ #(A ∩ B) + 1 := by
  rw [mem_finTraceMemLast] at hA hB
  rw [Set.isTIntersecting_iff] at hL'
  have hc := hL' (mem_coe.mpr hA) (mem_coe.mpr hB)
  rw [insert_last_map_inter_insert_last_map,
    card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), card_map] at hc
  exact hc

private lemma propAK_step {w m : ℕ} (hw : 2 ≤ w) (hUm : PropUnion w m) (hAKm : PropAK w m) :
    PropAK w (m + 1) := by
  classical
  intro t L ht1 htn hL
  rcases eq_or_lt_of_le htn with rfl | htm_lt
  · have hsub : L ⊆ akSetFamily (m + 1) (m + 1) (akWeightedOptRadius (m + 1) w (m + 1)) := by
      intro A hA
      have hw_opt : akWeightedOptRadius (m + 1) w (m + 1) = 0 := by
        simp [akWeightedOptRadius_def]
      rw [hw_opt, mem_akSetFamily, add_zero, mul_zero, add_zero]
      rw [Set.isTIntersecting_iff] at hL
      have hcard := hL (mem_coe.mpr hA) (mem_coe.mpr hA)
      rw [inter_self] at hcard
      have hAu : A = univ := eq_univ_of_card A (le_antisymm (card_le_univ A) (by simpa using hcard))
      rw [hAu, univ_inter, card_finInitialSegment_of_le le_rfl]
    exact complPowCardSum_mono hsub
  have htm : t ≤ m := Nat.lt_succ_iff.mp htm_lt
  let S : Finset (Finset (Finset (Fin (m + 1)))) :=
    univ.filter fun 𝒜 ↦ (𝒜 : Set (Finset (Fin (m + 1)))).IsTIntersecting t
  have hLmem : L ∈ S := mem_filter.mpr ⟨mem_univ L, hL⟩
  obtain ⟨L₀, hL₀S, hL₀max⟩ := exists_max_image S (complPowCardSum w) ⟨L, hLmem⟩
  have hL₀t : (L₀ : Set (Finset (Fin (m + 1)))).IsTIntersecting t := (mem_filter.mp hL₀S).2
  have hL_le : complPowCardSum w L ≤ complPowCardSum w L₀ := hL₀max L hLmem
  have hL₀up : IsUpperSet (L₀ : Set (Finset (Fin (m + 1)))) := by
    rw [coe_isUpperSet_iff]
    intro A B hA hAB
    by_contra hBn
    have hins : ((insert B L₀ : Finset (Finset (Fin (m + 1)))) :
        Set (Finset (Fin (m + 1)))).IsTIntersecting t := by
      rw [Set.isTIntersecting_iff] at hL₀t ⊢
      intro X hX Y hY
      rcases mem_insert.mp (mem_coe.mp hX) with rfl | hXL₀ <;>
        rcases mem_insert.mp (mem_coe.mp hY) with rfl | hYL₀
      · rw [inter_self]
        exact (hL₀t (mem_coe.mpr hA) (mem_coe.mpr hA)).trans
          (by rw [inter_self]; exact card_le_card hAB)
      · exact (hL₀t (mem_coe.mpr hA) (mem_coe.mpr hYL₀)).trans
          (card_le_card (inter_subset_inter hAB Subset.rfl))
      · exact (hL₀t (mem_coe.mpr hXL₀) (mem_coe.mpr hA)).trans
          (card_le_card (inter_subset_inter Subset.rfl hAB))
      · exact hL₀t (mem_coe.mpr hXL₀) (mem_coe.mpr hYL₀)
    have hle := hL₀max (insert B L₀) (mem_filter.mpr ⟨mem_univ _, hins⟩)
    rw [complPowCardSum_insert hBn] at hle
    have hpos : 0 < w ^ (Fintype.card (Fin (m + 1)) - #B) := Nat.pow_pos (by omega)
    omega
  obtain ⟨L', hreach, hlc, hinv, _, _⟩ :=
    exists_isCoordShiftReachable_isLeftCompressed_of_invariant
      (P := fun 𝒜 : Finset (Finset (Fin (m + 1))) ↦
        (𝒜 : Set (Finset (Fin (m + 1)))).IsTIntersecting t ∧
          IsUpperSet (𝒜 : Set (Finset (Fin (m + 1)))))
      ⟨hL₀t, hL₀up⟩ fun 𝒜 ih i j hij ↦ ⟨ih.1.coordShift hij.ne, isUpperSet_coordShift ih.2 i j⟩
  rcases hinv with ⟨hL't, hL'up⟩
  have hwL' : complPowCardSum w L' = complPowCardSum w L₀ :=
    isCoordShiftReachable_complPowCardSum_eq w hreach
  have hmax : ∀ 𝒜 : Finset (Finset (Fin (m + 1))),
      (𝒜 : Set (Finset (Fin (m + 1)))).IsTIntersecting t →
        complPowCardSum w 𝒜 ≤ complPowCardSum w L' := fun 𝒜 h𝒜 ↦
    (hL₀max 𝒜 (mem_filter.mpr ⟨mem_univ _, h𝒜⟩)).trans_eq hwL'.symm
  refine hL_le.trans (hwL'.symm.trans_le ?_)
  have hsub : finTraceNotMemLast L' ⊆ finTraceMemLast L' := by
    intro A hA
    rw [mem_finTraceNotMemLast] at hA
    rw [mem_finTraceMemLast]
    rw [coe_isUpperSet_iff] at hL'up
    exact hL'up hA (subset_insert _ _)
  set R := finTraceMemLast L' \ finTraceNotMemLast L'
  rcases R.eq_empty_or_nonempty with hRempty | hRne
  · have htrace : finTraceMemLast L' = finTraceNotMemLast L' :=
      subset_antisymm (sdiff_eq_empty_iff_subset.mp hRempty) hsub
    exact propAK_of_trace_eq hw hAKm ht1 htm hL't htrace
  · have hRmem : ∀ ⦃A⦄, A ∈ R → ∃ B ∈ R, #(A ∩ B) = t - 1 ∧ A ∪ B = univ := by
      intro A hA
      have hA1 : A ∈ finTraceMemLast L' := (mem_sdiff.mp hA).1
      have hA0 : A ∉ finTraceNotMemLast L' := (mem_sdiff.mp hA).2
      have hAnL : A.map Fin.castSuccEmb ∉ L' := fun hm ↦ hA0 (mem_finTraceNotMemLast.mpr hm)
      have hnot_int : ¬ ((insert (A.map Fin.castSuccEmb) L' : Finset (Finset (Fin (m + 1)))) :
          Set (Finset (Fin (m + 1)))).IsTIntersecting t := by
        intro hint
        have hle := hmax (insert (A.map Fin.castSuccEmb) L') hint
        rw [complPowCardSum_insert hAnL] at hle
        have hpos : 0 < w ^ (Fintype.card (Fin (m + 1)) - #(A.map Fin.castSuccEmb)) :=
          Nat.pow_pos (by omega)
        omega
      rw [Set.isTIntersecting_iff] at hnot_int hL't
      push Not at hnot_int
      obtain ⟨X, hX, Y, hY, hlt⟩ := hnot_int
      have hgeA : t ≤ #A := card_ge_of_mem_finTraceMemLast htm hL't hlc hA1
      have hcases : ∃ C ∈ L', #(A.map Fin.castSuccEmb ∩ C) < t := by
        rcases mem_insert.mp (mem_coe.mp hX) with rfl | hXL' <;>
          rcases mem_insert.mp (mem_coe.mp hY) with rfl | hYL'
        · rw [inter_self, card_map] at hlt; omega
        · exact ⟨Y, hYL', hlt⟩
        · exact ⟨X, hXL', by rwa [inter_comm] at hlt⟩
        · exact ((hL't (mem_coe.mpr hXL') (mem_coe.mpr hYL')).not_gt hlt).elim
      obtain ⟨C, hCL', hClt⟩ := hcases
      have hClast : Fin.last m ∈ C := by
        by_contra hCnlast
        have hc := hL't (mem_coe.mpr (mem_finTraceMemLast.mp hA1)) (mem_coe.mpr hCL')
        rw [insert_inter_of_notMem hCnlast] at hc
        omega
      set B := (C.erase (Fin.last m)).preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      have hCB : insert (Fin.last m) (B.map Fin.castSuccEmb) = C :=
        insert_map_preimage_castSucc_eq' hClast
      have hB1 : B ∈ finTraceMemLast L' := mem_finTraceMemLast.mpr (hCB.symm ▸ hCL')
      rw [← hCB, map_inter_insert_last_map, card_map] at hClt
      have hge_sub := inter_card_ge_sub_one_of_mem_finTraceMemLast hL't hA1 hB1
      have hinter_eq : #(A ∩ B) = t - 1 := by omega
      have hBn0 : B ∉ finTraceNotMemLast L' := by
        intro hB0
        rw [mem_finTraceNotMemLast] at hB0
        have hc := hL't (mem_coe.mpr (mem_finTraceMemLast.mp hA1)) (mem_coe.mpr hB0)
        rw [insert_last_map_inter_map, card_map] at hc
        omega
      exact ⟨B, mem_sdiff.mpr ⟨hB1, hBn0⟩, hinter_eq,
        union_eq_univ_of_inter_card_eq_sub_one ht1 hL't hlc hA1 hB1 hinter_eq⟩
    have hRsame : ∀ ⦃A⦄, A ∈ R → 2 * #A = m + t - 1 := by
      intro A₀ hA₀
      by_contra hne
      obtain ⟨B₀, hB₀, hinter₀, huniv₀⟩ := hRmem hA₀
      have hsum₀ : #A₀ + #B₀ = m + t - 1 := by
        have := card_inter_add_card_union A₀ B₀
        rw [hinter₀, huniv₀, card_univ, Fintype.card_fin] at this
        omega
      have hswap_bound : ∀ s : ℕ, 2 * s ≠ m + t - 1 → s ≤ m + t - 1 →
          #{B ∈ R | #B = m + t - 1 - s} * w ^ (m + 1 - (m + t - 1 - s)) ≤
            #{A ∈ R | #A = s} * w ^ (m - s) := by
        intro s hs hsm
        set s' := m + t - 1 - s
        set P := {A ∈ R | #A = s}
        set Q := {B ∈ R | #B = s'}
        have hPsub : P ⊆ finTraceMemLast L' := fun _ h ↦ (mem_sdiff.mp (mem_filter.mp h).1).1
        have hQsub : Q ⊆ finTraceMemLast L' := fun _ h ↦ (mem_sdiff.mp (mem_filter.mp h).1).1
        have hQdisj : Disjoint Q (finTraceNotMemLast L') := by
          rw [disjoint_left]; intro X hXQ
          exact (mem_sdiff.mp (mem_filter.mp hXQ).1).2
        have hint : ((swapLast L' P Q : Finset (Finset (Fin (m + 1)))) :
            Set (Finset (Fin (m + 1)))).IsTIntersecting t := by
          refine isTIntersecting_swapLast hL't hQsub ?_ ?_
          · intro B₁ hB₁ B₂ hB₂
            have hge := inter_card_ge_sub_one_of_mem_finTraceMemLast hL't (hQsub hB₁) (hQsub hB₂)
            by_contra hlt
            have heq : #(B₁ ∩ B₂) = t - 1 := by omega
            have hun :=
              union_eq_univ_of_inter_card_eq_sub_one ht1 hL't hlc (hQsub hB₁) (hQsub hB₂) heq
            have hadd := card_inter_add_card_union B₁ B₂
            rw [heq, hun, card_univ, Fintype.card_fin,
              (mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2] at hadd
            omega
          · intro B hB A hA
            rw [mem_sdiff] at hA
            have hge := inter_card_ge_sub_one_of_mem_finTraceMemLast hL't (hQsub hB) hA.1
            by_contra hlt
            have heq : #(B ∩ A) = t - 1 := by omega
            have hAn0 : A ∉ finTraceNotMemLast L' := by
              intro hA0
              rw [mem_finTraceNotMemLast] at hA0
              have hc := hL't (mem_coe.mpr (mem_finTraceMemLast.mp (hQsub hB))) (mem_coe.mpr hA0)
              rw [insert_last_map_inter_map, card_map] at hc
              omega
            have hun :=
              union_eq_univ_of_inter_card_eq_sub_one ht1 hL't hlc (hQsub hB) hA.1 heq
            have hadd := card_inter_add_card_union B A
            rw [heq, hun, card_univ, Fintype.card_fin, (mem_filter.mp hB).2] at hadd
            exact hA.2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hA.1, hAn0⟩, by omega⟩)
        have hle := hmax (swapLast L' P Q) hint
        have hsum := complPowCardSum_swapLast (w := w) hPsub hQdisj
        have hPsum : ∑ A ∈ P, w ^ (m - #A) = #P * w ^ (m - s) := by
          rw [sum_congr rfl fun A hA ↦ by rw [(mem_filter.mp hA).2],
            sum_const, nsmul_eq_mul, Nat.cast_id]
        have hQsum : ∑ B ∈ Q, w ^ (m + 1 - #B) = #Q * w ^ (m + 1 - s') := by
          rw [sum_congr rfl fun B hB ↦ by rw [(mem_filter.mp hB).2],
            sum_const, nsmul_eq_mul, Nat.cast_id]
        rw [hPsum, hQsum] at hsum
        omega
      set a := #A₀
      set b := #B₀
      have h1 := hswap_bound a hne (by omega)
      have h2 := hswap_bound b (by omega) (by omega)
      rw [show m + t - 1 - a = b by omega] at h1
      rw [show m + t - 1 - b = a by omega] at h2
      have ha_pos : 0 < #{A ∈ R | #A = a} := card_pos.mpr ⟨A₀, mem_filter.mpr ⟨hA₀, rfl⟩⟩
      have hb_pos : 0 < #{B ∈ R | #B = b} := card_pos.mpr ⟨B₀, mem_filter.mpr ⟨hB₀, rfl⟩⟩
      have ha_le : a ≤ m := by simpa using card_le_univ A₀
      have hb_le : b ≤ m := by simpa using card_le_univ B₀
      have hprod := Nat.mul_le_mul h1 h2
      have hpow1 : m + 1 - b = (m - b) + 1 := by omega
      have hpow2 : m + 1 - a = (m - a) + 1 := by omega
      rw [hpow1, hpow2] at hprod
      have hfac : #{B ∈ R | #B = b} * #{A ∈ R | #A = a} * w ^ (m - a) * w ^ (m - b) * w ^ 2 ≤
          #{B ∈ R | #B = b} * #{A ∈ R | #A = a} * w ^ (m - a) * w ^ (m - b) * 1 := by
        calc #{B ∈ R | #B = b} * #{A ∈ R | #A = a} * w ^ (m - a) * w ^ (m - b) * w ^ 2
            = (#{B ∈ R | #B = b} * w ^ ((m - b) + 1)) *
                (#{A ∈ R | #A = a} * w ^ ((m - a) + 1)) := by rw [pow_succ', pow_succ']; ring
          _ ≤ (#{A ∈ R | #A = a} * w ^ (m - a)) * (#{B ∈ R | #B = b} * w ^ (m - b)) := hprod
          _ = #{B ∈ R | #B = b} * #{A ∈ R | #A = a} * w ^ (m - a) * w ^ (m - b) * 1 := by ring
      have hpos_fac : 0 < #{B ∈ R | #B = b} * #{A ∈ R | #A = a} * w ^ (m - a) * w ^ (m - b) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb_pos ha_pos) (Nat.pow_pos (by omega)))
          (Nat.pow_pos (by omega))
      have hw2 : w ^ 2 ≤ 1 := Nat.le_of_mul_le_mul_left hfac hpos_fac
      have hge4 : 4 ≤ w ^ 2 := by nlinarith
      omega
    obtain ⟨A₀, hA₀⟩ := hRne
    set k := #A₀
    have hk_eq : ∀ ⦃A⦄, A ∈ R → #A = k := fun A hA ↦ by
      have h1 := hRsame hA
      have h2 := hRsame hA₀
      omega
    have hk2 : 2 * k = m + t - 1 := hRsame hA₀
    have htk : t ≤ k := card_ge_of_mem_finTraceMemLast htm hL't hlc (mem_sdiff.mp hA₀).1
    have hkm : k < m := by omega
    set r' := k - t + 1
    have hr'_pos : 1 ≤ r' := by omega
    have hmr' : m + 1 = t + 2 * r' := by omega
    have hkr' : k + r' = m := by omega
    let RPos : Fin m → Finset (Finset (Fin m)) := fun x ↦ {A ∈ R | x ∈ A}
    let RNeg : Fin m → Finset (Finset (Fin m)) := fun x ↦ {A ∈ R | x ∉ A}
    have hLx_int : ∀ x : Fin m, ((swapLast L' (RPos x) (RNeg x) :
        Finset (Finset (Fin (m + 1)))) : Set (Finset (Fin (m + 1)))).IsTIntersecting t := by
      intro x
      refine isTIntersecting_swapLast hL't (fun A hA ↦ (mem_sdiff.mp (mem_filter.mp hA).1).1)
        ?_ ?_
      · intro B₁ hB₁ B₂ hB₂
        have hB₁m := (mem_sdiff.mp (mem_filter.mp hB₁).1).1
        have hB₂m := (mem_sdiff.mp (mem_filter.mp hB₂).1).1
        have hge := inter_card_ge_sub_one_of_mem_finTraceMemLast hL't hB₁m hB₂m
        by_contra hlt
        have heq : #(B₁ ∩ B₂) = t - 1 := by omega
        have hun := union_eq_univ_of_inter_card_eq_sub_one ht1 hL't hlc hB₁m hB₂m heq
        have hx : x ∈ B₁ ∪ B₂ := hun.symm ▸ mem_univ x
        rcases mem_union.mp hx with hx1 | hx2
        · exact (mem_filter.mp hB₁).2 hx1
        · exact (mem_filter.mp hB₂).2 hx2
      · intro B hB A hA
        rw [mem_sdiff] at hA
        have hBm := (mem_sdiff.mp (mem_filter.mp hB).1).1
        have hge := inter_card_ge_sub_one_of_mem_finTraceMemLast hL't hBm hA.1
        by_contra hlt
        have heq : #(B ∩ A) = t - 1 := by omega
        have hAn0 : A ∉ finTraceNotMemLast L' := by
          intro hA0
          rw [mem_finTraceNotMemLast] at hA0
          have hc := hL't (mem_coe.mpr (mem_finTraceMemLast.mp hBm)) (mem_coe.mpr hA0)
          rw [insert_last_map_inter_map, card_map] at hc
          omega
        have hun := union_eq_univ_of_inter_card_eq_sub_one ht1 hL't hlc hBm hA.1 heq
        have hx : x ∈ B ∪ A := hun.symm ▸ mem_univ x
        have hxA : x ∈ A := (mem_union.mp hx).resolve_left (mem_filter.mp hB).2
        exact hA.2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hA.1, hAn0⟩, hxA⟩)
    have hLx_ineq : ∀ x : Fin m, w * #(RNeg x) ≤ #(RPos x) := by
      intro x
      have hPsub : RPos x ⊆ finTraceMemLast L' :=
        fun A hA ↦ (mem_sdiff.mp (mem_filter.mp hA).1).1
      have hQdisj : Disjoint (RNeg x) (finTraceNotMemLast L') := by
        rw [disjoint_left]; intro A hA
        exact (mem_sdiff.mp (mem_filter.mp hA).1).2
      have hsum := complPowCardSum_swapLast (w := w) hPsub hQdisj
      have hle := hmax (swapLast L' (RPos x) (RNeg x)) (hLx_int x)
      have hPsum : ∑ A ∈ RPos x, w ^ (m - #A) = #(RPos x) * w ^ (m - k) := by
        rw [sum_congr rfl fun A hA ↦ by rw [hk_eq (mem_filter.mp hA).1],
          sum_const, nsmul_eq_mul, Nat.cast_id]
      have hQsum : ∑ B ∈ RNeg x, w ^ (m + 1 - #B) = (w * #(RNeg x)) * w ^ (m - k) := by
        have hconst : ∑ B ∈ RNeg x, w ^ (m + 1 - #B) = ∑ _ ∈ RNeg x, w * w ^ (m - k) := by
          refine sum_congr rfl fun B hB ↦ ?_
          rw [hk_eq (mem_filter.mp hB).1, show m + 1 - k = (m - k) + 1 by omega, pow_succ']
        rw [hconst, sum_const, nsmul_eq_mul, Nat.cast_id]
        ring
      rw [hPsum, hQsum] at hsum
      have hpow_le : (w * #(RNeg x)) * w ^ (m - k) ≤ #(RPos x) * w ^ (m - k) := by omega
      exact Nat.le_of_mul_le_mul_right hpow_le (Nat.pow_pos (by omega))
    have hRx_ineq : ∀ x : Fin m, w * #R ≤ (w + 1) * #(RPos x) := by
      intro x
      have hpart : #R = #(RPos x) + #(RNeg x) := by
        simpa [RPos, RNeg] using (card_filter_add_card_filter_not (fun A ↦ x ∈ A) (s := R)).symm
      calc w * #R = w * #(RPos x) + w * #(RNeg x) := by rw [hpart, Nat.mul_add]
        _ ≤ w * #(RPos x) + #(RPos x) := Nat.add_le_add_left (hLx_ineq x) _
        _ = (w + 1) * #(RPos x) := by ring
    have hr_pos_sum : ∑ x : Fin m, (w + 1) * #(RPos x) = (w + 1) * (k * #R) := by
      rw [← mul_sum]
      congr 1
      have hcnt : ∑ x : Fin m, #(RPos x) =
          ∑ x : Fin m, ∑ A ∈ R, if x ∈ A then 1 else 0 :=
        sum_congr rfl fun x _ ↦ by rw [card_eq_sum_ones, sum_filter]
      rw [hcnt, sum_comm]
      have hinner : ∑ A ∈ R, ∑ x : Fin m, (if x ∈ A then 1 else 0) = ∑ A ∈ R, #A :=
        sum_congr rfl fun A _ ↦ by
          rw [← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter, univ_inter]
      rw [hinner, sum_congr rfl fun A hA ↦ hk_eq hA, sum_const, nsmul_eq_mul, Nat.cast_id]
      ring
    have hsum_ineq : m * (w * #R) ≤ (w + 1) * (k * #R) := by
      have hl : ∑ _ ∈ (univ : Finset (Fin m)), w * #R = m * (w * #R) := by
        simp [nsmul_eq_mul]
      calc m * (w * #R) = ∑ _ ∈ (univ : Finset (Fin m)), w * #R := hl.symm
        _ ≤ ∑ x : Fin m, (w + 1) * #(RPos x) := sum_le_sum fun x _ ↦ hRx_ineq x
        _ = (w + 1) * (k * #R) := hr_pos_sum
    have hRcard_pos : 0 < #R := card_pos.mpr ⟨A₀, hA₀⟩
    have hmw : m * w ≤ (w + 1) * k := by
      have hmul : (m * w) * #R ≤ ((w + 1) * k) * #R := by nlinarith
      exact Nat.le_of_mul_le_mul_right hmul hRcard_pos
    have hbound_r' : (w + 1) * r' ≤ m := by
      have hsub_mul : (w + 1) * k + (w + 1) * r' = (w + 1) * m := by
        calc (w + 1) * k + (w + 1) * r' = (w + 1) * (k + r') := by ring
          _ = (w + 1) * m := by rw [hkr']
      nlinarith
    rcases eq_or_lt_of_le hbound_r' with hbeq | hblt
    · have hm_pos : 0 < m := by
        have hpos1 : 0 < (w + 1) * r' := Nat.mul_pos (by omega) hr'_pos
        omega
      let x₀ : Fin m := ⟨0, hm_pos⟩
      have heq_x0 : w * #R = (w + 1) * #(RPos x₀) := by
        have hsum_eq : ∑ x : Fin m, (w + 1) * #(RPos x) =
            ∑ _ ∈ (univ : Finset (Fin m)), w * #R := by
          have hl : ∑ _ ∈ (univ : Finset (Fin m)), w * #R = m * (w * #R) := by
            simp [nsmul_eq_mul]
          have hmw_eq : m * (w * #R) = (w + 1) * (k * #R) := by
            have hk_val : k = w * r' := by
              have : (w + 1) * r' = w * r' + r' := by ring
              omega
            calc m * (w * #R) = ((w + 1) * r') * (w * #R) := congrArg (· * (w * #R)) hbeq.symm
              _ = (w + 1) * (k * #R) := by rw [hk_val]; ring
          exact hr_pos_sum.trans (hmw_eq.symm.trans hl.symm)
        by_contra hne0
        have hlt0 : w * #R < (w + 1) * #(RPos x₀) := lt_of_le_of_ne (hRx_ineq x₀) hne0
        have hlt_sum : ∑ _ ∈ (univ : Finset (Fin m)), w * #R <
            ∑ x : Fin m, (w + 1) * #(RPos x) :=
          sum_lt_sum (fun x _ ↦ hRx_ineq x) ⟨x₀, mem_univ x₀, hlt0⟩
        omega
      have hLx0_eq : complPowCardSum w L' =
          complPowCardSum w (swapLast L' (RPos x₀) (RNeg x₀)) := by
        have hPsub : RPos x₀ ⊆ finTraceMemLast L' :=
          fun A hA ↦ (mem_sdiff.mp (mem_filter.mp hA).1).1
        have hQdisj : Disjoint (RNeg x₀) (finTraceNotMemLast L') := by
          rw [disjoint_left]; intro A hA
          exact (mem_sdiff.mp (mem_filter.mp hA).1).2
        have hsum := complPowCardSum_swapLast (w := w) hPsub hQdisj
        have hPsum : ∑ A ∈ RPos x₀, w ^ (m - #A) = #(RPos x₀) * w ^ (m - k) := by
          rw [sum_congr rfl fun A hA ↦ by rw [hk_eq (mem_filter.mp hA).1],
            sum_const, nsmul_eq_mul, Nat.cast_id]
        have hQsum : ∑ B ∈ RNeg x₀, w ^ (m + 1 - #B) = (w * #(RNeg x₀)) * w ^ (m - k) := by
          have hconst : ∑ B ∈ RNeg x₀, w ^ (m + 1 - #B) = ∑ _ ∈ RNeg x₀, w * w ^ (m - k) := by
            refine sum_congr rfl fun B hB ↦ ?_
            rw [hk_eq (mem_filter.mp hB).1, show m + 1 - k = (m - k) + 1 by omega, pow_succ']
          rw [hconst, sum_const, nsmul_eq_mul, Nat.cast_id]; ring
        have hpart : #R = #(RPos x₀) + #(RNeg x₀) := by
          simpa [RPos, RNeg] using (card_filter_add_card_filter_not (fun A ↦ x₀ ∈ A) (s := R)).symm
        have hPN : w * #(RNeg x₀) = #(RPos x₀) := by
          have hmul : w * #(RPos x₀) + w * #(RNeg x₀) = w * #(RPos x₀) + #(RPos x₀) := by
            calc w * #(RPos x₀) + w * #(RNeg x₀) = w * #R := by rw [hpart, Nat.mul_add]
              _ = (w + 1) * #(RPos x₀) := heq_x0
              _ = w * #(RPos x₀) + #(RPos x₀) := by ring
          exact Nat.add_left_cancel hmul
        rw [hPsum, hQsum, hPN] at hsum
        omega
      have hdisj : Disjoint (RPos x₀) (RNeg x₀) := by
        rw [disjoint_left]; intro A h1 h2
        exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hPQ : RPos x₀ ∪ RNeg x₀ = R := by
        ext A; simp only [RPos, RNeg, mem_union, mem_filter]; tauto
      have htrace := finTraceMemLast_swapLast_eq_finTraceNotMemLast hsub hPQ hdisj
      rw [hLx0_eq]
      exact propAK_of_trace_eq hw hAKm ht1 htm (hLx_int x₀) htrace
    · have hm_r' : (w + 1) * r' + 1 ≤ m := by omega
      have hU_compl : HasUnionProperty 2 (2 * r') (L'ᶜˢ) := by
        rw [hasUnionProperty_two_iff]
        intro C hC D hD
        rw [mem_compls] at hC hD
        rw [Set.isTIntersecting_iff] at hL't
        have hc := hL't (mem_coe.mpr hC) (mem_coe.mpr hD)
        have hcc : Cᶜ ∩ Dᶜ = (C ∪ D)ᶜ := by rw [compl_union]
        rw [hcc, card_compl, Fintype.card_fin] at hc
        omega
      have hU_bd := propUnion_step hw hUm hr'_pos hm_r' hU_compl
      rw [powCardSum_compls] at hU_bd
      have hzero : (m + 1) - (t + 2 * r') = 0 := by omega
      have hak_eq : complPowCardSum w (akSetFamily (m + 1) t r') =
          ∑ j ∈ range (r' + 1), (m + 1).choose j * w ^ j := by
        rw [complPowCardSum_akSetFamily w (by omega), hzero, pow_zero, one_mul, ← hmr']
      refine (hU_bd.trans_eq hak_eq.symm).trans ?_
      exact complPowCardSum_akSetFamily_le_akWeightedOptRadius hw ht1 (by omega)

private lemma propUnion_succ {w m : ℕ} (hw : 2 ≤ w) (hUm : PropUnion w m)
    (hAKm1 : PropAK w (m + 1)) : PropUnion w (m + 1) := by
  intro r ℱ hm1 hℱ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hsub : ℱ ⊆ {(∅ : Finset (Fin (m + 1)))} := by
      intro A hA
      rw [hasUnionProperty_two_iff] at hℱ
      have hc := hℱ hA hA
      rw [union_self, mul_zero, Nat.le_zero, card_eq_zero] at hc
      exact mem_singleton.mpr hc
    calc powCardSum w ℱ ≤ powCardSum w {(∅ : Finset (Fin (m + 1)))} := powCardSum_mono hsub
      _ = 1 := by simp [powCardSum_def]
      _ = ∑ j ∈ range (0 + 1), (m + 1).choose j * w ^ j := by simp
  · rcases eq_or_lt_of_le hm1 with heq | hlt
    · set t := (w - 1) * r + 1
      have ht1 : 1 ≤ t := by omega
      have htm1 : t ≤ m + 1 := by
        have : (w - 1) * r ≤ (w + 1) * r := Nat.mul_le_mul_right r (by omega)
        omega
      have hLint : ((ℱᶜˢ : Finset (Finset (Fin (m + 1)))) :
          Set (Finset (Fin (m + 1)))).IsTIntersecting t := by
        rw [Set.isTIntersecting_iff]
        intro A hA B hB
        rw [mem_coe, mem_compls] at hA hB
        rw [hasUnionProperty_two_iff] at hℱ
        have hc := hℱ hA hB
        have hcc : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by rw [← compl_inter, compl_compl]
        rw [hcc, card_compl, Fintype.card_fin]
        have : (w + 1) * r = (w - 1) * r + 2 * r := by
          calc (w + 1) * r = (w - 1 + 2) * r := by rw [show w - 1 + 2 = w + 1 by omega]
            _ = (w - 1) * r + 2 * r := by ring
        omega
      have hbd := hAKm1 t (ℱᶜˢ) ht1 htm1 hLint
      rw [complPowCardSum_compls] at hbd
      have hrhs : ∀ n : ℕ, n = (w + 1) * r + 1 →
          complPowCardSum w (akSetFamily n t (akWeightedOptRadius n w t)) =
            ∑ j ∈ range (r + 1), n.choose j * w ^ j := by
        rintro _ rfl
        exact complPowCardSum_akSetFamily_boundary_eq hw hr
      exact hbd.trans_eq (hrhs (m + 1) heq.symm)
    · exact propUnion_step hw hUm hr (Nat.lt_succ_iff.mp hlt) hℱ

private lemma propUnion_and_propAK {w : ℕ} (hw : 2 ≤ w) :
    ∀ n : ℕ, PropUnion w n ∧ PropAK w n := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro r _ h _; omega
    · intro t _ _ _; omega
  | succ m ih =>
    have hAKm1 : PropAK w (m + 1) := propAK_step hw ih.1 ih.2
    exact ⟨propUnion_succ hw ih.1 hAKm1, hAKm1⟩

/-- **Weighted $2r$-union theorem** (Ahlswede--Khachatrian): if `2 ≤ w` and `ℱ` is a family of
subsets of a finite type `α` with `(w + 1) * r + 1 ≤ Fintype.card α` and
`HasUnionProperty 2 (2 * r) ℱ` (`#(A ∪ B) ≤ 2 * r` for all `A, B ∈ ℱ`), then
`powCardSum w ℱ ≤ ∑ j ∈ range (r + 1), (Fintype.card α).choose j * w ^ j`. -/
theorem powCardSum_le_of_hasUnionProperty {α : Type*} [Fintype α] [DecidableEq α] {w r : ℕ}
    (hw : 2 ≤ w) (hn : (w + 1) * r + 1 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : HasUnionProperty 2 (2 * r) ℱ) :
    powCardSum w ℱ ≤ ∑ j ∈ range (r + 1), (Fintype.card α).choose j * w ^ j := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← powCardSum_map w e.toEmbedding ℱ]
  exact (propUnion_and_propAK hw (Fintype.card α)).1 r _ hn (hasUnionProperty_map e.toEmbedding hℱ)

/-- **Weighted Ahlswede--Khachatrian $t$-intersection theorem on `Fin n`**: for `2 ≤ w`, `t ≤ n`,
and any `t`-intersecting family `L : Finset (Finset (Fin n))`,
`complPowCardSum w L ≤ complPowCardSum w (akSetFamily n t (akWeightedOptRadius n w t))`. -/
theorem complPowCardSum_le_akSetFamily_of_isTIntersecting {n w t : ℕ} (hw : 2 ≤ w) (ht : t ≤ n)
    {L : Finset (Finset (Fin n))} (hL : (L : Set (Finset (Fin n))).IsTIntersecting t) :
    complPowCardSum w L ≤ complPowCardSum w (akSetFamily n t (akWeightedOptRadius n w t)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · rw [akWeightedOptRadius_eq_zero_of_le_two n w (by omega), akSetFamily_zero_zero]
    exact complPowCardSum_mono (subset_univ L)
  · exact (propUnion_and_propAK hw n).2 t L ht1 ht hL

/-- **Weighted Ahlswede--Khachatrian $t$-intersection theorem**: for `2 ≤ w`, `t ≤ Fintype.card α`,
and any `t`-intersecting family `L : Finset (Finset α)`, `complPowCardSum w L` is bounded above by
`(w + 1) ^ (n - (t + 2 * r*)) * ∑ j ∈ range (r* + 1), (t + 2 * r*).choose j * w ^ j`, where
`n = Fintype.card α` and `r* = akWeightedOptRadius n w t`. -/
theorem complPowCardSum_le_of_isTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {w t : ℕ} (hw : 2 ≤ w) (ht : t ≤ Fintype.card α) {L : Finset (Finset α)}
    (hL : (L : Set (Finset α)).IsTIntersecting t) :
    complPowCardSum w L ≤
      (w + 1) ^ (Fintype.card α - (t + 2 * akWeightedOptRadius (Fintype.card α) w t)) *
        ∑ j ∈ range (akWeightedOptRadius (Fintype.card α) w t + 1),
          (t + 2 * akWeightedOptRadius (Fintype.card α) w t).choose j * w ^ j := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← complPowCardSum_equiv w e L]
  have h1 :=
    complPowCardSum_le_akSetFamily_of_isTIntersecting hw ht (isTIntersecting_map e.toEmbedding hL)
  exact h1.trans_eq (complPowCardSum_akSetFamily w (add_two_mul_akWeightedOptRadius_le ht))

end WeightedTheorems

/-! ### 2. Concrete `[Nontrivial]` sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 7` at `w = 2`, `t = 4`:
`akWeightedOptRadius 7 2 4 = 1`, `akSetFamily 7 4 1` is `4`-intersecting with strictly larger
co-subset weight `39 > 27` than `akSetFamily 7 4 0`, and positive/negative `IsTIntersecting`
and `HasUnionProperty` instances coexist on `Fin 7`. -/
theorem exists_akSetFamily_witnesses_fin_seven :
    Nontrivial (Fin 7) ∧
      akWeightedOptRadius 7 2 4 = 1 ∧
      complPowCardSum 2 (akSetFamily 7 4 0) = 27 ∧
      complPowCardSum 2 (akSetFamily 7 4 1) = 39 ∧
      ((akSetFamily 7 4 1 : Finset (Finset (Fin 7))) : Set (Finset (Fin 7))).IsTIntersecting 4 ∧
      (∃ ℱ : Finset (Finset (Fin 7)),
        ¬ (ℱ : Set (Finset (Fin 7))).IsTIntersecting 4) ∧
      HasUnionProperty 2 2 ({∅, {0, 1}} : Finset (Finset (Fin 7))) ∧
      ¬ HasUnionProperty 2 2 ({{0}, {1, 2, 3}} : Finset (Finset (Fin 7))) := by
  refine ⟨inferInstance, by decide, ?_, ?_, isTIntersecting_akSetFamily (by decide), ?_, ?_, ?_⟩
  · rw [complPowCardSum_akSetFamily 2 (by decide)]; decide
  · rw [complPowCardSum_akSetFamily 2 (by decide)]; decide
  · refine ⟨{∅}, fun h ↦ ?_⟩
    rw [Set.isTIntersecting_iff] at h
    have hc := h (mem_coe.mpr (mem_singleton_self ∅)) (mem_coe.mpr (mem_singleton_self ∅))
    simp at hc
  · rw [hasUnionProperty_two_iff]
    intro A hA B hB
    simp only [mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> decide
  · rw [hasUnionProperty_two_iff]
    push Not
    refine ⟨{0}, mem_insert_self _ _, {1, 2, 3}, mem_insert_of_mem (mem_singleton_self _), ?_⟩
    decide

end Witnesses

end Finset
