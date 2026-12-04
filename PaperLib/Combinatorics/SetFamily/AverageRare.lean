/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.ClosureSystem
public import PaperLib.Combinatorics.SetFamily.UnionClosed

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Degree Sum, Average-Rarity, Traces, and the Roots-per-Vertex Conjecture

This module develops, under standard Lean axioms, the normalized degree sum (`PaperLib.Finset.nds`)
and average-rarity (`PaperLib.Finset.IsAverageRareOn`, `PaperLib.Finset.IsRareOn`) for finite set
families on a ground set `V : Finset α`, duality with union-closed element abundance, the
union-sum double-counting identity and disjoint-union product formula for `nds`, parallel elements
(`PaperLib.Finset.IsParallelIn`) and element-deletion traces (`PaperLib.Finset.eraseTrace`) with
injectivity and exact `nds` balance, the canonical open Roots-per-Vertex Conjecture
(`PaperLib.Finset.RootsPerVertexConjectureFor`, `PaperLib.Finset.RootsPerVertexConjectureAt`,
`PaperLib.Finset.RootsPerVertexConjecture`), unconditional base cases at ground sizes `0` and `1`,
and the unconditional theorem that every non-root vertex is rare in a rooted-set closure system
(`PaperLib.Finset.isRareOn_of_notMem_roots`).

## Main definitions

* `PaperLib.Finset.nds`: the normalized degree sum `2 * ∑ F ∈ ℱ, #F - #ℱ * #V : ℤ`.
* `PaperLib.Finset.IsAverageRareOn`, `PaperLib.Finset.IsRareOn`: average-rarity (`nds V ℱ ≤ 0`)
  and rare elements (`u ∈ V ∧ 2 * memberFreq ℱ u ≤ #ℱ`).
* `PaperLib.Finset.sumFamily`: disjoint-union product family of two finite set families on
  `α ⊕ β`.
* `PaperLib.Finset.IsParallelIn`, `PaperLib.Finset.HasParallelPartnerIn`,
  `PaperLib.Finset.eraseTrace`: parallel elements and element-deletion trace `ℱ.image (·.erase u)`.
* `PaperLib.Finset.RootsPerVertexConjectureFor`, `PaperLib.Finset.RootsPerVertexConjectureAt`,
  `PaperLib.Finset.RootsPerVertexConjecture`: pointwise, fixed-size, and global statements of the
  Roots-per-Vertex Conjecture.

## Main results

* `PaperLib.Finset.sum_memberFreq_eq_sum_card_of_subset`, `PaperLib.Finset.nds_eq_sum_sub_card`,
  `PaperLib.Finset.isAverageRareOn_iff_real`, `PaperLib.Finset.IsAverageRareOn.exists_isRareOn`,
  `PaperLib.Finset.nds_image_sdiff_ground`: incidence double counting, average-frequency
  characterization, pigeonhole rare-element existence, and Boolean-complement duality.
* `PaperLib.Finset.sum_union_card_eq`, `PaperLib.Finset.nds_sumFamily`: union-sum double-counting
  identity and disjoint-union product formula for `nds`.
* `PaperLib.Finset.injOn_erase_of_hasParallelPartnerIn`,
  `PaperLib.Finset.card_eraseTrace_of_hasParallelPartnerIn`,
  `PaperLib.Finset.memberFreq_eraseTrace_of_ne`,
  `PaperLib.Finset.sum_card_eq_sum_card_eraseTrace_add_memberFreq`,
  `PaperLib.Finset.nds_eq_nds_eraseTrace_add`, `PaperLib.Finset.nds_le_nds_eraseTrace`: trace
  injectivity in the presence of a parallel partner and the exact `nds` balance identity.
* `PaperLib.Finset.rootsPerVertexConjecture_iff_forall_type`,
  `PaperLib.Finset.rootsPerVertexConjectureAt_zero`,
  `PaperLib.Finset.rootsPerVertexConjectureAt_one`,
  `PaperLib.Finset.not_isAverageRareOn_empty_stem_fin_two`,
  `PaperLib.Finset.isRareOn_of_notMem_roots`: ground-set transport equivalence, base cases at `0`
  and `1`, sharpness when `∅ ∉ ℱ`, and unconditional rarity of every non-root vertex.

## References

* Konrad Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications 65, Cambridge
  University Press, Cambridge, 1997, `doi:10.1017/cbo9780511574719`.
* Martin Aigner, *Combinatorial Theory*, Classics in Mathematics, Springer, Berlin, 1997,
  `doi:10.1007/978-3-642-59101-3`.
* Henning Bruhn and Oliver Schaudt, *The Journey of the Union-Closed Sets Conjecture*, Graphs and
  Combinatorics 31 (2015), 2043–2074, `doi:10.1007/s00373-014-1515-0`.
-/

public section

open Finset

namespace PaperLib.Finset

section AverageRare

section NdsDefs

variable {α : Type*} {V : Finset α} {ℱ : Finset (Finset α)}

/-- The *normalized degree sum* (`NDS`) of a set family `ℱ` relative to a ground set `V : Finset α`,
defined as the integer `2 * ∑ F ∈ ℱ, #F - #ℱ * #V`. -/
@[expose]
def nds (V : Finset α) (ℱ : Finset (Finset α)) : ℤ :=
  2 * ∑ F ∈ ℱ, (#F : ℤ) - (#ℱ : ℤ) * (#V : ℤ)

theorem nds_def (V : Finset α) (ℱ : Finset (Finset α)) :
    nds V ℱ = 2 * ∑ F ∈ ℱ, (#F : ℤ) - (#ℱ : ℤ) * (#V : ℤ) := rfl

@[simp]
theorem nds_empty (V : Finset α) : nds V ∅ = 0 := by simp [nds_def]

/-- A finite set family `ℱ` is *average-rare* on `V` if `nds V ℱ ≤ 0`. -/
@[expose]
def IsAverageRareOn (V : Finset α) (ℱ : Finset (Finset α)) : Prop :=
  nds V ℱ ≤ 0

theorem isAverageRareOn_def (V : Finset α) (ℱ : Finset (Finset α)) :
    IsAverageRareOn V ℱ = (nds V ℱ ≤ 0) := rfl

@[simp, grind =]
theorem isAverageRareOn_iff : IsAverageRareOn V ℱ ↔ nds V ℱ ≤ 0 := Iff.rfl

/-- Invariant cardinality of `nds` under injective ground-set embeddings `e : α ↪ β`. -/
@[simp]
theorem nds_image_map {β : Type*} [DecidableEq β] (e : α ↪ β) :
    nds (V.map e) (ℱ.image (fun A : Finset α ↦ A.map e)) = nds V ℱ := by
  have hinj : Function.Injective (fun A : Finset α ↦ A.map e) := map_injective e
  rw [nds_def, nds_def, card_image_of_injective _ hinj, card_map,
    sum_image (fun _ _ _ _ h ↦ hinj h)]
  simp_rw [card_map]

end NdsDefs

section AverageRareFacts

variable {α : Type*} [DecidableEq α] {V : Finset α} {ℱ : Finset (Finset α)}

/-- An element `u ∈ V` is *rare* in `ℱ` on `V` if `u ∈ V` and `2 * memberFreq ℱ u ≤ #ℱ`. -/
@[expose]
def IsRareOn (V : Finset α) (ℱ : Finset (Finset α)) (u : α) : Prop :=
  u ∈ V ∧ 2 * memberFreq ℱ u ≤ #ℱ

theorem isRareOn_def (V : Finset α) (ℱ : Finset (Finset α)) (u : α) :
    IsRareOn V ℱ u = (u ∈ V ∧ 2 * memberFreq ℱ u ≤ #ℱ) := rfl

@[grind =]
theorem isRareOn_iff {u : α} : IsRareOn V ℱ u ↔ u ∈ V ∧ 2 * memberFreq ℱ u ≤ #ℱ := Iff.rfl

/-- Incidence double counting on a ground set `V` containing every member of `ℱ`:
`∑ u ∈ V, memberFreq ℱ u = ∑ F ∈ ℱ, #F`. -/
theorem sum_memberFreq_eq_sum_card_of_subset (hsub : ∀ F ∈ ℱ, F ⊆ V) :
    ∑ u ∈ V, memberFreq ℱ u = ∑ F ∈ ℱ, #F := by
  simp_rw [memberFreq_def, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun F hF ↦ ?_
  rw [← card_filter]
  congr 1
  ext u
  simp only [mem_filter, and_iff_right_iff_imp]
  exact fun hu ↦ hsub F hF hu

/-- Decomposition of `nds V ℱ` as `∑ u ∈ V, (2 * memberFreq ℱ u - #ℱ)` when `∀ F ∈ ℱ, F ⊆ V`. -/
theorem nds_eq_sum_sub_card (hsub : ∀ F ∈ ℱ, F ⊆ V) :
    nds V ℱ = ∑ u ∈ V, (2 * (memberFreq ℱ u : ℤ) - (#ℱ : ℤ)) := by
  rw [nds_def, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, mul_comm (#V : ℤ)]
  congr 2
  have hsum := sum_memberFreq_eq_sum_card_of_subset hsub
  exact_mod_cast hsum.symm

/-- Real-valued average-degree characterization of `IsAverageRareOn` when `V` and `ℱ` are
nonempty and `∀ F ∈ ℱ, F ⊆ V`. -/
theorem isAverageRareOn_iff_real (hsub : ∀ F ∈ ℱ, F ⊆ V) (hV : V.Nonempty) (hℱ : ℱ.Nonempty) :
    IsAverageRareOn V ℱ ↔
      (∑ u ∈ V, (memberFreq ℱ u : ℝ) / (#ℱ : ℝ)) / (#V : ℝ) ≤ 1 / 2 := by
  have hVpos : (0 : ℝ) < (#V : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hV)
  have hℱpos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hℱ)
  rw [isAverageRareOn_iff, nds_def]
  have hcast : 2 * ∑ F ∈ ℱ, (#F : ℤ) - (#ℱ : ℤ) * (#V : ℤ) ≤ 0 ↔
      2 * ∑ F ∈ ℱ, (#F : ℝ) ≤ (#ℱ : ℝ) * (#V : ℝ) := by
    have h1 : (2 * ∑ F ∈ ℱ, (#F : ℤ) ≤ (#ℱ : ℤ) * (#V : ℤ)) ↔
        2 * ∑ F ∈ ℱ, (#F : ℤ) - (#ℱ : ℤ) * (#V : ℤ) ≤ 0 := by omega
    rw [← h1]
    constructor <;> intro h <;> exact_mod_cast h
  rw [hcast]
  have hsumR : ∑ F ∈ ℱ, (#F : ℝ) = ∑ u ∈ V, (memberFreq ℱ u : ℝ) := by
    exact_mod_cast (sum_memberFreq_eq_sum_card_of_subset hsub).symm
  have hsumDiv : ∑ u ∈ V, (memberFreq ℱ u : ℝ) / (#ℱ : ℝ) =
      (∑ u ∈ V, (memberFreq ℱ u : ℝ)) / (#ℱ : ℝ) := by
    simp only [div_eq_mul_inv, ← sum_mul]
  rw [hsumR, hsumDiv, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- **Pigeonhole rare element**: every average-rare family `ℱ` of subsets of a nonempty ground set
`V` admits a rare element `u ∈ V`. -/
theorem IsAverageRareOn.exists_isRareOn (hsub : ∀ F ∈ ℱ, F ⊆ V) (hV : V.Nonempty)
    (har : IsAverageRareOn V ℱ) : ∃ u : α, IsRareOn V ℱ u := by
  by_contra! hnot
  have hgt : ∀ u ∈ V, 0 < 2 * (memberFreq ℱ u : ℤ) - (#ℱ : ℤ) := fun u hu ↦ by
    have h := hnot u
    rw [isRareOn_iff, not_and] at h
    have hlt := Nat.lt_of_not_le (h hu)
    omega
  have hpos : 0 < ∑ u ∈ V, (2 * (memberFreq ℱ u : ℤ) - (#ℱ : ℤ)) := sum_pos hgt hV
  rw [← nds_eq_sum_sub_card hsub] at hpos
  exact not_le_of_gt hpos har

/-- **Complementation duality for `nds`**: replacing each `F ∈ ℱ` by `V \ F` negates `nds V ℱ`. -/
theorem nds_image_sdiff_ground (hsub : ∀ F ∈ ℱ, F ⊆ V) :
    nds V (ℱ.image (fun F ↦ V \ F)) = -nds V ℱ := by
  have hinj : Set.InjOn (fun F : Finset α ↦ V \ F) (ℱ : Set (Finset α)) := by
    intro A hA B hB hEq
    have hA' := hsub A hA
    have hB' := hsub B hB
    have h := congrArg (fun S ↦ V \ S) hEq
    rwa [_root_.sdiff_sdiff_eq_self hA', _root_.sdiff_sdiff_eq_self hB'] at h
  rw [nds_def, nds_def, card_image_of_injOn hinj, sum_image (fun A hA B hB hEq ↦ hinj hA hB hEq)]
  have hsum : ∑ F ∈ ℱ, (#(V \ F) : ℤ) = (#ℱ : ℤ) * (#V : ℤ) - ∑ F ∈ ℱ, (#F : ℤ) := by
    have hpt : ∀ F ∈ ℱ, (#(V \ F) : ℤ) = (#V : ℤ) - (#F : ℤ) := fun F hF ↦ by
      have hcard : #(V \ F) + #F = #V := card_sdiff_add_card_eq_card (hsub F hF)
      omega
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hsum]
  ring

/-- **Union-sum double counting identity**: for any finite set families `ℱ₁, ℱ₂`,
`∑ A ∈ ℱ₁, ∑ B ∈ ℱ₂, #(A ∪ B)` decomposes via inclusion–exclusion. -/
theorem sum_union_card_eq (ℱ₁ ℱ₂ : Finset (Finset α)) :
    ∑ A ∈ ℱ₁, ∑ B ∈ ℱ₂, (#(A ∪ B) : ℤ) =
      (#ℱ₂ : ℤ) * ∑ A ∈ ℱ₁, (#A : ℤ) + (#ℱ₁ : ℤ) * ∑ B ∈ ℱ₂, (#B : ℤ) -
        ∑ A ∈ ℱ₁, ∑ B ∈ ℱ₂, (#(A ∩ B) : ℤ) := by
  have hpt : ∀ A ∈ ℱ₁, ∀ B ∈ ℱ₂,
      (#(A ∪ B) : ℤ) = (#A : ℤ) + (#B : ℤ) - (#(A ∩ B) : ℤ) := fun A _ B _ ↦ by
    have hcard := card_union_add_card_inter A B
    omega
  calc
    ∑ A ∈ ℱ₁, ∑ B ∈ ℱ₂, (#(A ∪ B) : ℤ)
      = ∑ A ∈ ℱ₁, ∑ B ∈ ℱ₂, ((#A : ℤ) + (#B : ℤ) - (#(A ∩ B) : ℤ)) :=
        sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ hpt A hA B hB
    _ = ∑ A ∈ ℱ₁, (∑ _ ∈ ℱ₂, (#A : ℤ) + ∑ B ∈ ℱ₂, (#B : ℤ) - ∑ B ∈ ℱ₂, (#(A ∩ B) : ℤ)) := by
        refine sum_congr rfl fun A _ ↦ ?_
        simp only [sum_sub_distrib, sum_add_distrib]
    _ = (#ℱ₂ : ℤ) * ∑ A ∈ ℱ₁, (#A : ℤ) + (#ℱ₁ : ℤ) * ∑ B ∈ ℱ₂, (#B : ℤ) -
        ∑ A ∈ ℱ₁, ∑ B ∈ ℱ₂, (#(A ∩ B) : ℤ) := by
        simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]

/-- Disjoint-union sum family of `ℱ₁ : Finset (Finset α)` and `ℱ₂ : Finset (Finset β)` on
`α ⊕ β`. -/
@[expose]
def sumFamily {β : Type*} [DecidableEq β] (ℱ₁ : Finset (Finset α)) (ℱ₂ : Finset (Finset β)) :
    Finset (Finset (α ⊕ β)) :=
  (ℱ₁ ×ˢ ℱ₂).image (fun p ↦ p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    p.2.map ⟨Sum.inr, Sum.inr_injective⟩)

theorem sumFamily_def {β : Type*} [DecidableEq β] (ℱ₁ : Finset (Finset α))
    (ℱ₂ : Finset (Finset β)) :
    sumFamily ℱ₁ ℱ₂ =
      (ℱ₁ ×ˢ ℱ₂).image (fun p ↦ p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        p.2.map ⟨Sum.inr, Sum.inr_injective⟩) := rfl

private lemma sumPair_injective {β : Type*} [DecidableEq β] :
    Function.Injective (fun p : Finset α × Finset β ↦
      p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ hEq
  refine Prod.ext (ext fun a ↦ ?_) (ext fun b ↦ ?_)
  · simpa using congrArg (Sum.inl a ∈ ·) hEq
  · simpa using congrArg (Sum.inr b ∈ ·) hEq

theorem mem_sumFamily {β : Type*} [DecidableEq β] {ℱ₁ : Finset (Finset α)}
    {ℱ₂ : Finset (Finset β)} {S : Finset (α ⊕ β)} :
    S ∈ sumFamily ℱ₁ ℱ₂ ↔
      ∃ A ∈ ℱ₁, ∃ B ∈ ℱ₂,
        A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ = S := by
  simp only [sumFamily_def, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

@[simp]
theorem card_sumFamily {β : Type*} [DecidableEq β] (ℱ₁ : Finset (Finset α))
    (ℱ₂ : Finset (Finset β)) : #(sumFamily ℱ₁ ℱ₂) = #ℱ₁ * #ℱ₂ := by
  rw [sumFamily_def, card_image_of_injective _ sumPair_injective, card_product]

/-- **Product formula for `nds` on disjoint unions**: for families `ℱ₁` on `V₁ : Finset α` and
`ℱ₂` on `V₂ : Finset β`,
`nds (V₁.disjSum V₂) (sumFamily ℱ₁ ℱ₂) = #ℱ₂ * nds V₁ ℱ₁ + #ℱ₁ * nds V₂ ℱ₂`. -/
theorem nds_sumFamily {β : Type*} [DecidableEq β] (V₁ : Finset α) (V₂ : Finset β)
    (ℱ₁ : Finset (Finset α)) (ℱ₂ : Finset (Finset β)) :
    nds (V₁.disjSum V₂) (sumFamily ℱ₁ ℱ₂) =
      (#ℱ₂ : ℤ) * nds V₁ ℱ₁ + (#ℱ₁ : ℤ) * nds V₂ ℱ₂ := by
  rw [nds_def, sumFamily_def, card_image_of_injective _ sumPair_injective, card_product,
    sum_image (fun _ _ _ _ h ↦ sumPair_injective h), card_disjSum]
  have hsum : ∑ p ∈ ℱ₁ ×ˢ ℱ₂,
      (#(p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩) : ℤ) =
      (#ℱ₂ : ℤ) * ∑ A ∈ ℱ₁, (#A : ℤ) + (#ℱ₁ : ℤ) * ∑ B ∈ ℱ₂, (#B : ℤ) := by
    have hpt : ∀ p : Finset α × Finset β,
        (#(p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩) : ℤ) =
          (#p.1 : ℤ) + (#p.2 : ℤ) := fun ⟨A, B⟩ ↦ by
      have hdisj : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
          (B.map ⟨Sum.inr, Sum.inr_injective⟩) :=
        disjoint_left.mpr fun x h₁ h₂ ↦ by
          obtain ⟨a, _, rfl⟩ := mem_map.mp h₁
          obtain ⟨b, _, hEq⟩ := mem_map.mp h₂
          cases hEq
      rw [card_union_of_disjoint hdisj, card_map, card_map]
      push_cast
      rfl
    simp_rw [hpt, sum_product, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [hsum, nds_def, nds_def, Nat.cast_mul, Nat.cast_add]
  ring

end AverageRareFacts

end AverageRare

section Trace

variable {α : Type*} [DecidableEq α] {V : Finset α} {ℱ : Finset (Finset α)}

/-- Two elements `u, v : α` are *parallel* in `ℱ` if they belong to the exact same members of
`ℱ`. -/
@[expose]
def IsParallelIn (ℱ : Finset (Finset α)) (u v : α) : Prop :=
  ℱ.filter (u ∈ ·) = ℱ.filter (v ∈ ·)

theorem isParallelIn_def (ℱ : Finset (Finset α)) (u v : α) :
    IsParallelIn ℱ u v = (ℱ.filter (u ∈ ·) = ℱ.filter (v ∈ ·)) := rfl

@[grind =]
theorem isParallelIn_iff {u v : α} :
    IsParallelIn ℱ u v ↔ ∀ F ∈ ℱ, (u ∈ F ↔ v ∈ F) := by
  rw [isParallelIn_def]
  constructor
  · intro h F hF
    have hmem := congrArg (F ∈ ·) h
    simpa [mem_filter, hF] using hmem
  · intro h
    ext F
    simp only [mem_filter]
    exact ⟨fun ⟨hF, hu⟩ ↦ ⟨hF, (h F hF).mp hu⟩, fun ⟨hF, hv⟩ ↦ ⟨hF, (h F hF).mpr hv⟩⟩

/-- Predicate asserting that `u` has a distinct parallel partner `v ≠ u` in `ℱ`. -/
@[expose]
def HasParallelPartnerIn (ℱ : Finset (Finset α)) (u : α) : Prop :=
  ∃ v : α, v ≠ u ∧ IsParallelIn ℱ u v

theorem hasParallelPartnerIn_def (ℱ : Finset (Finset α)) (u : α) :
    HasParallelPartnerIn ℱ u = (∃ v : α, v ≠ u ∧ IsParallelIn ℱ u v) := rfl

@[grind =]
theorem hasParallelPartnerIn_iff {u : α} :
    HasParallelPartnerIn ℱ u ↔ ∃ v : α, v ≠ u ∧ IsParallelIn ℱ u v := Iff.rfl

/-- Element-deletion *trace* of `ℱ` at `u`: the family `{F.erase u | F ∈ ℱ}`. -/
@[expose]
def eraseTrace (u : α) (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  ℱ.image (·.erase u)

theorem eraseTrace_def (u : α) (ℱ : Finset (Finset α)) :
    eraseTrace u ℱ = ℱ.image (·.erase u) := rfl

@[simp, grind =]
theorem mem_eraseTrace {u : α} {F' : Finset α} :
    F' ∈ eraseTrace u ℱ ↔ ∃ F ∈ ℱ, F.erase u = F' :=
  mem_image

/-- If `F ⊆ V`, then every member of `eraseTrace u ℱ` is a subset of `V.erase u`. -/
theorem eraseTrace_subset_erase (hsub : ∀ F ∈ ℱ, F ⊆ V) (u : α) :
    ∀ F' ∈ eraseTrace u ℱ, F' ⊆ V.erase u := by
  intro F' hF'
  obtain ⟨F, hF, rfl⟩ := mem_eraseTrace.mp hF'
  exact erase_subset_erase u (hsub F hF)

/-- **Trace injectivity**: if `u` has a parallel partner in `ℱ`, then `F ↦ F.erase u` is injective
on `ℱ`. -/
theorem injOn_erase_of_hasParallelPartnerIn {u : α} (hpar : HasParallelPartnerIn ℱ u) :
    Set.InjOn (·.erase u) (ℱ : Set (Finset α)) := by
  obtain ⟨v, hvu, huv⟩ := hpar
  intro F₁ hF₁ F₂ hF₂ hEq
  have hv₁₂ : v ∈ F₁ ↔ v ∈ F₂ := by
    have hmem := congrArg (v ∈ ·) hEq
    simpa [mem_erase, hvu] using hmem
  have hu₁₂ : u ∈ F₁ ↔ u ∈ F₂ := by
    rw [isParallelIn_iff.mp huv F₁ hF₁, isParallelIn_iff.mp huv F₂ hF₂]
    exact hv₁₂
  ext x
  by_cases hxu : x = u
  · subst hxu; exact hu₁₂
  · have hmem := congrArg (x ∈ ·) hEq
    simpa [mem_erase, hxu] using hmem

/-- When `u` has a parallel partner in `ℱ`, `eraseTrace u ℱ` has the same cardinality as `ℱ`. -/
theorem card_eraseTrace_of_hasParallelPartnerIn {u : α} (hpar : HasParallelPartnerIn ℱ u) :
    #(eraseTrace u ℱ) = #ℱ :=
  card_image_of_injOn (injOn_erase_of_hasParallelPartnerIn hpar)

/-- When `u` has a parallel partner in `ℱ`, tracing at `u` preserves the frequency of every
element `w ≠ u`. -/
theorem memberFreq_eraseTrace_of_ne {u w : α} (hpar : HasParallelPartnerIn ℱ u) (hwu : w ≠ u) :
    memberFreq (eraseTrace u ℱ) w = memberFreq ℱ w := by
  have hinj := injOn_erase_of_hasParallelPartnerIn hpar
  rw [memberFreq_def, memberFreq_def]
  have hfilter : (eraseTrace u ℱ).filter (w ∈ ·) = (ℱ.filter (w ∈ ·)).image (·.erase u) := by
    ext F'
    simp only [mem_filter, mem_eraseTrace, mem_image]
    constructor
    · rintro ⟨⟨F, hF, rfl⟩, hw⟩
      exact ⟨F, ⟨hF, (mem_erase.mp hw).2⟩, rfl⟩
    · rintro ⟨F, ⟨hF, hw⟩, rfl⟩
      exact ⟨⟨F, hF, rfl⟩, mem_erase.mpr ⟨hwu, hw⟩⟩
  rw [hfilter, card_image_of_injOn (hinj.mono (filter_subset _ ℱ))]

/-- Sum-of-sizes identity under tracing at `u` with a parallel partner:
`∑ F ∈ ℱ, #F = ∑ F' ∈ eraseTrace u ℱ, #F' + memberFreq ℱ u`. -/
theorem sum_card_eq_sum_card_eraseTrace_add_memberFreq {u : α}
    (hpar : HasParallelPartnerIn ℱ u) :
    ∑ F ∈ ℱ, #F = ∑ F' ∈ eraseTrace u ℱ, #F' + memberFreq ℱ u := by
  have hinj := injOn_erase_of_hasParallelPartnerIn hpar
  rw [eraseTrace_def, sum_image (fun A hA B hB hEq ↦ hinj hA hB hEq), memberFreq_def, card_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun F _ ↦ ?_
  by_cases hu : u ∈ F
  · simp only [hu, ↓reduceIte]
    exact (card_erase_add_one hu).symm
  · simp [hu]

/-- **NDS trace identity**: if `u ∈ V` has a parallel partner in `ℱ`, then
`nds V ℱ = nds (V.erase u) (eraseTrace u ℱ) + 2 * memberFreq ℱ u - #ℱ`. -/
theorem nds_eq_nds_eraseTrace_add {u : α} (huV : u ∈ V) (hpar : HasParallelPartnerIn ℱ u) :
    nds V ℱ =
      nds (V.erase u) (eraseTrace u ℱ) + 2 * (memberFreq ℱ u : ℤ) - (#ℱ : ℤ) := by
  have hcard : #(eraseTrace u ℱ) = #ℱ := card_eraseTrace_of_hasParallelPartnerIn hpar
  have hVcard : #(V.erase u) + 1 = #V := card_erase_add_one huV
  have hsum := sum_card_eq_sum_card_eraseTrace_add_memberFreq hpar
  rw [nds_def, nds_def, hcard]
  have hsumZ : ∑ F ∈ ℱ, (#F : ℤ) =
      ∑ F' ∈ eraseTrace u ℱ, (#F' : ℤ) + (memberFreq ℱ u : ℤ) := by
    exact_mod_cast hsum
  have hVcardZ : (#V : ℤ) = (#(V.erase u) : ℤ) + 1 := by exact_mod_cast hVcard.symm
  rw [hsumZ, hVcardZ]
  ring

/-- Tracing out a rare element `u ∈ V` with a parallel partner in `ℱ` does not increase `nds`. -/
theorem nds_le_nds_eraseTrace {u : α} (hrare : IsRareOn V ℱ u)
    (hpar : HasParallelPartnerIn ℱ u) :
    nds V ℱ ≤ nds (V.erase u) (eraseTrace u ℱ) := by
  rw [nds_eq_nds_eraseTrace_add hrare.1 hpar]
  have hle : 2 * (memberFreq ℱ u : ℤ) ≤ (#ℱ : ℤ) := by exact_mod_cast hrare.2
  omega

end Trace

section ConjectureAndNonRoots

variable {α : Type*} [DecidableEq α]

/-- Pointwise **Roots-per-Vertex Conjecture** property (Hachimori–Kashiwabara, 2025) for a
ground set `V : Finset α` and rooted-set family `𝒜`: if `𝒜` is a unique-root family on `V`
generating a closure system containing `∅`, then `closureSystemOfRooted V 𝒜` is average-rare on
`V`. -/
@[expose]
def RootsPerVertexConjectureFor (V : Finset α) (𝒜 : Finset (RootedSet α)) : Prop :=
  IsUniqueRootFamilyOn V 𝒜 →
    ∅ ∈ closureSystemOfRooted V 𝒜 →
      IsAverageRareOn V (closureSystemOfRooted V 𝒜)

theorem rootsPerVertexConjectureFor_def (V : Finset α) (𝒜 : Finset (RootedSet α)) :
    RootsPerVertexConjectureFor V 𝒜 =
      (IsUniqueRootFamilyOn V 𝒜 →
        ∅ ∈ closureSystemOfRooted V 𝒜 →
          IsAverageRareOn V (closureSystemOfRooted V 𝒜)) := rfl

theorem rootsPerVertexConjectureFor_iff (V : Finset α) (𝒜 : Finset (RootedSet α)) :
    RootsPerVertexConjectureFor V 𝒜 ↔
      IsUniqueRootFamilyOn V 𝒜 →
        ∅ ∈ closureSystemOfRooted V 𝒜 →
          IsAverageRareOn V (closureSystemOfRooted V 𝒜) := Iff.rfl

/-- Conditional elimination of `RootsPerVertexConjectureFor` for a closure system `ℱ` generated by
a unique-root family `𝒜`. -/
theorem RootsPerVertexConjectureFor.isAverageRareOn {V : Finset α} {𝒜 : Finset (RootedSet α)}
    {ℱ : Finset (Finset α)} (hconj : RootsPerVertexConjectureFor V 𝒜)
    (hgen : GeneratesClosureSystemOn V 𝒜 ℱ) (huniq : IsUniqueRootFamilyOn V 𝒜)
    (hemp : ∅ ∈ ℱ) : IsAverageRareOn V ℱ := by
  rw [← hgen.2] at hemp ⊢
  exact hconj huniq hemp

/-- **Roots-per-Vertex Conjecture** at ambient size `n : ℕ` on `Fin n`. -/
@[expose]
def RootsPerVertexConjectureAt (n : ℕ) : Prop :=
  ∀ 𝒜 : Finset (RootedSet (Fin n)), RootsPerVertexConjectureFor univ 𝒜

theorem rootsPerVertexConjectureAt_def (n : ℕ) :
    RootsPerVertexConjectureAt n =
      (∀ 𝒜 : Finset (RootedSet (Fin n)), RootsPerVertexConjectureFor univ 𝒜) := rfl

theorem rootsPerVertexConjectureAt_iff (n : ℕ) :
    RootsPerVertexConjectureAt n ↔
      ∀ (𝒜 : Finset (RootedSet (Fin n))),
        IsUniqueRootFamilyOn univ 𝒜 →
          (∀ r ∈ 𝒜, r.stem.Nonempty) →
            IsAverageRareOn univ (closureSystemOfRooted univ 𝒜) := by
  simp only [RootsPerVertexConjectureAt, RootsPerVertexConjectureFor,
    empty_mem_closureSystemOfRooted_iff]

/-- **Roots-per-Vertex Conjecture** (Hachimori–Kashiwabara, 2025): `RootsPerVertexConjectureAt n`
holds for every `n : ℕ`. -/
@[expose]
def RootsPerVertexConjecture : Prop := ∀ n : ℕ, RootsPerVertexConjectureAt n

theorem rootsPerVertexConjecture_def :
    RootsPerVertexConjecture = (∀ n : ℕ, RootsPerVertexConjectureAt n) := rfl

private lemma closureSystemOfRooted_image_map {β : Type*} [DecidableEq β] (e : α ↪ β)
    (V : Finset α) (𝒜 : Finset (RootedSet α)) :
    closureSystemOfRooted (V.map e) (𝒜.image (RootedSet.map e)) =
      (closureSystemOfRooted V 𝒜).image (fun A : Finset α ↦ A.map e) := by
  ext B
  simp only [mem_closureSystemOfRooted, mem_image]
  constructor
  · rintro ⟨hBV, hclosed⟩
    have hpre : ∃ A : Finset α, A ⊆ V ∧ A.map e = B := by
      refine ⟨B.preimage e e.injective.injOn, ?_, ?_⟩
      · intro a ha
        have hea : e a ∈ V.map e := hBV (mem_preimage.mp ha)
        exact (mem_map' e).mp hea
      · ext y
        simp only [mem_map, mem_preimage]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hy
          obtain ⟨a, _, rfl⟩ := mem_map.mp (hBV hy)
          exact ⟨a, hy, rfl⟩
    obtain ⟨A, hAV, rfl⟩ := hpre
    refine ⟨A, ⟨hAV, fun r hr hstem ↦ ?_⟩, rfl⟩
    have hmem : e r.root ∈ A.map e :=
      hclosed (r.map e) ⟨r, hr, rfl⟩ (by simpa [RootedSet.map_stem] using hstem)
    exact (mem_map' e).mp hmem
  · rintro ⟨A, ⟨hAV, hclosed⟩, rfl⟩
    refine ⟨map_subset_map.mpr hAV, fun s ⟨r, hr, hrs⟩ hstem ↦ ?_⟩
    subst hrs
    rw [RootedSet.map_stem, map_subset_map] at hstem
    rw [RootedSet.map_root, mem_map']
    exact hclosed r hr hstem

private lemma isUniqueRootFamilyOn_image_map_iff {β : Type*} [DecidableEq β] (e : α ↪ β)
    (V : Finset α) (𝒜 : Finset (RootedSet α)) :
    IsUniqueRootFamilyOn (V.map e) (𝒜.image (RootedSet.map e)) ↔ IsUniqueRootFamilyOn V 𝒜 := by
  rw [isUniqueRootFamilyOn_iff, isUniqueRootFamilyOn_iff]
  constructor
  · rintro ⟨hOn, huniq⟩
    refine ⟨fun r hr ↦ (RootedSet.map_on_iff e r V).mp
        (hOn (r.map e) (mem_image_of_mem (RootedSet.map e) hr)),
      fun r₁ hr₁ r₂ hr₂ hroot ↦ ?_⟩
    exact RootedSet.map_injective e (huniq (r₁.map e) (mem_image_of_mem (RootedSet.map e) hr₁)
      (r₂.map e) (mem_image_of_mem (RootedSet.map e) hr₂) (by simpa using congrArg e hroot))
  · rintro ⟨hOn, huniq⟩
    refine ⟨?_, ?_⟩
    · rintro _ hs
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
      exact (RootedSet.map_on_iff e r V).mpr (hOn r hr)
    · rintro _ hs₁ _ hs₂ hroot
      obtain ⟨r₁, hr₁, rfl⟩ := mem_image.mp hs₁
      obtain ⟨r₂, hr₂, rfl⟩ := mem_image.mp hs₂
      exact congrArg (RootedSet.map e) (huniq r₁ hr₁ r₂ hr₂ (e.injective hroot))

/-- Transport invariance of `RootsPerVertexConjectureFor` along injective ground-set embeddings. -/
theorem rootsPerVertexConjectureFor_image_map_iff {β : Type*} [DecidableEq β] (e : α ↪ β)
    (V : Finset α) (𝒜 : Finset (RootedSet α)) :
    RootsPerVertexConjectureFor (V.map e) (𝒜.image (RootedSet.map e)) ↔
      RootsPerVertexConjectureFor V 𝒜 := by
  simp only [RootsPerVertexConjectureFor, isUniqueRootFamilyOn_image_map_iff,
    closureSystemOfRooted_image_map, isAverageRareOn_iff, nds_image_map]
  have hemp : ∅ ∈ (closureSystemOfRooted V 𝒜).image (fun A : Finset α ↦ A.map e) ↔
      ∅ ∈ closureSystemOfRooted V 𝒜 := by
    simp only [mem_image, map_eq_empty, exists_eq_right]
  rw [hemp]

/-- `RootsPerVertexConjecture` is equivalent to `RootsPerVertexConjectureFor V 𝒜` holding over
arbitrary ground types `α : Type u` and arbitrary finite ground sets `V : Finset α`. -/
theorem rootsPerVertexConjecture_iff_forall_type.{u} :
    RootsPerVertexConjecture ↔
      ∀ {α : Type u} [DecidableEq α] (V : Finset α) (𝒜 : Finset (RootedSet α)),
        RootsPerVertexConjectureFor V 𝒜 := by
  constructor
  · intro hconj α _ V 𝒜 huniq hemp
    let e : ↥V ≃ Fin (Fintype.card ↥V) := Fintype.equivFin ↥V
    let j : Fin (Fintype.card ↥V) ↪ α :=
      e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
    have hV_eq : univ.map j = V := by
      ext x
      simp only [mem_map, mem_univ, true_and, j, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
    let mkPre : {r : RootedSet α // r ∈ 𝒜} → RootedSet (Fin (Fintype.card ↥V)) := fun r ↦
      ⟨r.1.stem.preimage j j.injective.injOn, e ⟨r.1.root, (huniq.on r.2).root_mem⟩, by
        simp only [mem_preimage, j, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Function.Embedding.subtype_apply, Equiv.symm_apply_apply]
        exact r.1.root_notMem_stem⟩
    have hmap : ∀ r (hr : r ∈ 𝒜), RootedSet.map j (mkPre ⟨r, hr⟩) = r := fun r hr ↦ by
      refine RootedSet.ext (ext fun x ↦ ?_) (by simp [mkPre, j])
      simp only [RootedSet.map_stem, mkPre, mem_map, mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hxV : x ∈ V := (huniq.on hr).stem_subset hx
        exact ⟨e ⟨x, hxV⟩, by simpa [j] using hx, by simp [j]⟩
    let 𝒜' : Finset (RootedSet (Fin (Fintype.card ↥V))) := 𝒜.attach.image mkPre
    have h𝒜'_eq : 𝒜'.image (RootedSet.map j) = 𝒜 := by
      ext r
      simp only [mem_image, 𝒜', mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, ⟨r₀, hr₀, rfl⟩, hEq⟩ ↦ hEq ▸ (hmap r₀ hr₀).symm ▸ hr₀,
        fun hr ↦ ⟨mkPre ⟨r, hr⟩, ⟨r, hr, rfl⟩, hmap r hr⟩⟩
    have hfin := hconj (Fintype.card ↥V) 𝒜'
    rw [← rootsPerVertexConjectureFor_image_map_iff j univ 𝒜', hV_eq, h𝒜'_eq] at hfin
    exact hfin huniq hemp
  · intro h n 𝒜
    let e : Fin n ↪ ULift.{u} (Fin n) := Equiv.ulift.symm.toEmbedding
    exact (rootsPerVertexConjectureFor_image_map_iff e univ 𝒜).mp
      (h (univ.map e) (𝒜.image (RootedSet.map e)))

/-- Unconditional validity of `RootsPerVertexConjectureAt 0`. -/
theorem rootsPerVertexConjectureAt_zero : RootsPerVertexConjectureAt 0 := by
  rw [rootsPerVertexConjectureAt_iff]
  intro 𝒜 _ _
  have hsub : closureSystemOfRooted (univ : Finset (Fin 0)) 𝒜 ⊆ {∅} := fun F _ ↦
    mem_singleton.mpr (eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x)
  rw [isAverageRareOn_iff, nds_def]
  have hsum : ∑ F ∈ closureSystemOfRooted (univ : Finset (Fin 0)) 𝒜, (#F : ℤ) = 0 := by
    refine sum_eq_zero fun F hF ↦ ?_
    simp [mem_singleton.mp (hsub hF)]
  rw [hsum]
  simp

/-- Unconditional validity of `RootsPerVertexConjectureAt 1`. -/
theorem rootsPerVertexConjectureAt_one : RootsPerVertexConjectureAt 1 := by
  rw [rootsPerVertexConjectureAt_iff]
  intro 𝒜 _ hne
  have h𝒜 : 𝒜 = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
    obtain ⟨x, hx⟩ := hne r hr
    have hneq := r.root_notMem_stem
    rw [Subsingleton.elim x r.root] at hx
    exact hneq hx
  subst h𝒜
  rw [isAverageRareOn_iff, nds_def]
  have hcl : closureSystemOfRooted (univ : Finset (Fin 1)) ∅ = {∅, {0}} := by decide
  rw [hcl]
  decide

/-- **Sharpness witness (`∅ ∉ ℱ`) for `RootsPerVertexConjecture`**: on `Fin 2`, the unique-root
family `{(∅, 0)}` generates `{ {0}, {0, 1} }`, which omits `∅` and has `nds = 2 > 0`. -/
theorem not_isAverageRareOn_empty_stem_fin_two :
    let V : Finset (Fin 2) := univ
    let r0 : RootedSet (Fin 2) := ⟨∅, 0, notMem_empty 0⟩
    IsUniqueRootFamilyOn V {r0} ∧
      ∅ ∉ closureSystemOfRooted V {r0} ∧
        ¬ IsAverageRareOn V (closureSystemOfRooted V {r0}) := by
  refine ⟨⟨fun r hr ↦ ?_, fun v _ ↦ ?_⟩, ?_, ?_⟩
  · rw [mem_singleton.mp hr]; simp
  · exact (card_filter_le _ _).trans (by simp)
  · simp
  · rw [isAverageRareOn_iff, nds_def]
    decide

/-- **Unconditional non-root rarity**: in any rooted-set closure system `closureSystemOfRooted V 𝒜`,
any vertex `u ∈ V` that appears as the root of no member of `𝒜` is rare in
`closureSystemOfRooted V 𝒜`. -/
theorem isRareOn_of_notMem_roots {V : Finset α} {𝒜 : Finset (RootedSet α)} {u : α}
    (huV : u ∈ V) (hno : ∀ r ∈ 𝒜, r.root ≠ u) :
    IsRareOn V (closureSystemOfRooted V 𝒜) u := by
  refine ⟨huV, ?_⟩
  set ℱ := closureSystemOfRooted V 𝒜
  have hpart := card_filter_add_card_filter_not (s := ℱ) (p := (u ∈ ·))
  have hinj : #(ℱ.filter (u ∈ ·)) ≤ #(ℱ.filter (u ∉ ·)) := by
    refine card_le_card_of_injOn (·.erase u) (fun F hF ↦ ?_) (fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_)
    · rw [mem_coe, mem_filter] at hF ⊢
      have hFmem : F ∈ closureSystemOfRooted V 𝒜 := hF.1
      rw [mem_closureSystemOfRooted] at hFmem
      refine ⟨mem_closureSystemOfRooted.mpr ⟨(erase_subset u F).trans hFmem.1,
        fun r hr hstem ↦ ?_⟩, notMem_erase u F⟩
      have hroot : r.root ∈ F := hFmem.2 r hr (hstem.trans (erase_subset u F))
      exact mem_erase.mpr ⟨hno r hr, hroot⟩
    · rw [mem_coe, mem_filter] at hF₁ hF₂
      simpa [insert_erase hF₁.2, insert_erase hF₂.2] using congrArg (insert u) hEq
  rw [memberFreq_def]
  omega

end ConjectureAndNonRoots

end PaperLib.Finset
