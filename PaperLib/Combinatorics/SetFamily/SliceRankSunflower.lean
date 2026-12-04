/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Combinatorics.SetFamily.Sunflower

import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.Additive.CapSet

/-!
# The Slice-Rank Method and the Naslund–Sawin 3-Sunflower-Free Theorem

This module develops `k`-sunflower-free finite set families over meet-semilattices, the
combinatorial characterization of `3`-element sunflowers, and the Naslund–Sawin exponential upper
bound for `3`-sunflower-free families via Tao's slice-rank polynomial method under standard Lean
axioms:

1. **`k`-Sunflower-free families (`Finset.IsSunflowerFree`)**:
   for a meet-semilattice `L`, `ℱ : Finset L` is *`k`-sunflower-free* if no `k`-element subfamily
   `𝒮 ⊆ ℱ` is a sunflower. We provide `_def` / `@[grind =]` `_iff`, monotonicity, `k = 0, 1, 2`
   and `#ℱ < k` API, `(partiteTransversalFamily r (k - 1)).IsSunflowerFree k`, and Erdős–Rado.
2. **Three-set sunflower characterization**:
   pairwise distinct `x, y, z` in `L` form a sunflower iff `x ⊓ y = y ⊓ z ∧ y ⊓ z = z ⊓ x`;
   pairwise distinct `X, Y, Z : Finset α` form a sunflower iff no `i : α` lies in precisely two.
3. **Naslund–Sawin `3`-sunflower-free theorem**:
   `HasSliceRankLe.diag_card_le` on `∏ i : α, (2 - x X i - x Y i - x Z i)` over `ℝ` gives
   `#ℱ ≤ 3 * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j` for uniform `3`-sunflower-free
   families (`n = Fintype.card α`). A Chernoff bound at `t = 1 / 2` and slice partitioning yield
   `#ℱ ≤ 3 * (n + 1) * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j`,
   `(#ℱ : ℝ) ≤ 3 * (n + 1) * (3 / 2 ^ (2 / 3)) ^ n`, and the `(3 / 2 ^ (2 / 3)) ^ ((1 + ε) * n)`
   asymptotic bound.
4. **Concrete `[Nontrivial]` witnesses**:
   uniform positive (`{{0, 1}, {1, 2}, {0, 2}}`) and negative (`{{0}, {1}, {2}}`) witnesses on
   `Fin 3`, optimal cardinality-`5` non-uniform witness on `Fin 3` with `#ℱ ≤ 5` sharpness, and a
   cardinality-`6` non-uniform witness on `Fin 4`.

## Main definitions

- `Finset.IsSunflowerFree`: predicate asserting that a finite family in a meet-semilattice
  contains no `k`-element sunflower.

## Main results

- `Finset.IsSunflowerFree.mono`, `Finset.isSunflowerFree_of_card_lt`,
  `Finset.isSunflowerFree_empty`, `Finset.isSunflowerFree_zero_iff`,
  `Finset.not_isSunflowerFree_zero`, `Finset.isSunflowerFree_one_iff`,
  `Finset.isSunflowerFree_two_iff`, `Finset.isSunflowerFree_two_iff_subsingleton`,
  `Finset.partiteTransversalFamily_isSunflowerFree`, `Finset.IsSunflowerFree.card_le_erdosRado`.
- `Set.isSunflower_triple_iff_inf_eq`, `Set.inter_eq_inter_iff_not_exists_exactly_two`,
  `Set.isSunflower_triple_iff_inter_eq`, `Set.isSunflower_triple_iff`,
  `Finset.IsSunflowerFree.exists_mem_exactly_two`.
- `Finset.IsSunflowerFree.card_le_of_card_eq`, `Finset.IsSunflowerFree.card_le_of_sized`,
  `Finset.sum_range_choose_div_three_le`, `Finset.IsSunflowerFree.card_le_mul_sum_choose`,
  `Finset.IsSunflowerFree.card_le_exp`, `Finset.exists_card_le_rpow_of_isSunflowerFree`.
- `Finset.isSunflowerFree_fin_three_triangle`, `Finset.not_isSunflowerFree_fin_three_singletons`,
  `Finset.isSunflowerFree_fin_three_nonuniform_five`,
  `Finset.card_le_five_of_isSunflowerFree_fin_three`,
  `Finset.isSunflowerFree_fin_four_nonuniform_six`.

## References

- E. Naslund and W. Sawin, *Upper bounds for sunflower-free sets*, Forum of Mathematics, Sigma
  **5** (2017), e15, doi:10.1017/fms.2017.12.
- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. **35**
  (1960), 85–90, doi:10.1112/jlms/s1-35.1.85.
- T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound*, 2016.
-/

public section

open PaperLib

/-! ### 1. `k`-Sunflower-Free Families -/

namespace Finset

section SemilatticeInf

variable {L : Type*} [SemilatticeInf L]

/-- A finite subset `ℱ` of a meet-semilattice `L` is *`k`-sunflower-free* if no `k`-element
subfamily `𝒮 ⊆ ℱ` is a sunflower. -/
@[expose]
def IsSunflowerFree (ℱ : Finset L) (k : ℕ) : Prop :=
  ∀ 𝒮 ⊆ ℱ, #𝒮 = k → ¬ Sunflower.IsSunflower (𝒮 : Set L)

/-- Definitional equality unfolding `Finset.IsSunflowerFree`. -/
theorem isSunflowerFree_def (ℱ : Finset L) (k : ℕ) :
    ℱ.IsSunflowerFree k = ∀ 𝒮 ⊆ ℱ, #𝒮 = k → ¬ Sunflower.IsSunflower (𝒮 : Set L) := rfl

/-- Elementwise characterization of `Finset.IsSunflowerFree`. -/
@[grind =]
theorem isSunflowerFree_iff {ℱ : Finset L} {k : ℕ} :
    ℱ.IsSunflowerFree k ↔ ∀ 𝒮 ⊆ ℱ, #𝒮 = k → ¬ Sunflower.IsSunflower (𝒮 : Set L) := Iff.rfl

/-- `ℱ` is `k`-sunflower-free if and only if there exists no `k`-element sunflower `𝒮 ⊆ ℱ`. -/
theorem isSunflowerFree_iff_not_exists_sunflower {ℱ : Finset L} {k : ℕ} :
    ℱ.IsSunflowerFree k ↔ ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set L) := by
  simp [isSunflowerFree_def]

/-- Being `k`-sunflower-free is downward closed under inclusion of finite families. -/
theorem IsSunflowerFree.mono {ℱ 𝒢 : Finset L} {k : ℕ} (hℱ𝒢 : ℱ ⊆ 𝒢)
    (h𝒢 : 𝒢.IsSunflowerFree k) : ℱ.IsSunflowerFree k :=
  fun 𝒮 h𝒮 hcard ↦ h𝒢 𝒮 (h𝒮.trans hℱ𝒢) hcard

/-- Every family of cardinality strictly less than `k` is vacuously `k`-sunflower-free. -/
theorem isSunflowerFree_of_card_lt {ℱ : Finset L} {k : ℕ} (hcard : #ℱ < k) :
    ℱ.IsSunflowerFree k :=
  fun _𝒮 h𝒮 h𝒮_card ↦ absurd (h𝒮_card ▸ card_le_card h𝒮) (not_le_of_gt hcard)

/-- For `1 ≤ k`, the empty family is `k`-sunflower-free. -/
theorem isSunflowerFree_empty {k : ℕ} (hk : 1 ≤ k) : (∅ : Finset L).IsSunflowerFree k :=
  isSunflowerFree_of_card_lt (by rw [card_empty]; omega)

/-- A finite family in a meet-semilattice `L` is `0`-sunflower-free if and only if `L` is empty. -/
@[simp]
theorem isSunflowerFree_zero_iff (ℱ : Finset L) : ℱ.IsSunflowerFree 0 ↔ IsEmpty L := by
  refine ⟨fun h ↦ ⟨fun c ↦ ?_⟩, fun _ 𝒮 _ _ hsun ↦ ?_⟩
  · have hEmpty : Sunflower.IsSunflower (∅ : Set L) :=
      let _ : Nonempty L := ⟨c⟩; Sunflower.isSunflower_empty
    exact h ∅ (empty_subset ℱ) card_empty (by simpa using hEmpty)
  · rcases Sunflower.isSunflower_iff.mp hsun with ⟨c, _⟩; exact IsEmpty.false c

/-- In any nonempty meet-semilattice `L`, no family is `0`-sunflower-free. -/
theorem not_isSunflowerFree_zero [Nonempty L] (ℱ : Finset L) : ¬ ℱ.IsSunflowerFree 0 := by
  rw [isSunflowerFree_zero_iff]; exact not_isEmpty_iff.mpr inferInstance

/-- A finite family `ℱ` is `1`-sunflower-free if and only if `ℱ = ∅`. -/
@[simp]
theorem isSunflowerFree_one_iff (ℱ : Finset L) : ℱ.IsSunflowerFree 1 ↔ ℱ = ∅ := by
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun x hx ↦ h {x} (singleton_subset_iff.mpr hx)
    (card_singleton x) (by rw [coe_singleton]; exact Sunflower.isSunflower_singleton x), ?_⟩
  rintro rfl; exact isSunflowerFree_empty (le_refl 1)

/-- A finite family `ℱ` is `2`-sunflower-free if and only if `#ℱ ≤ 1`. -/
@[simp]
theorem isSunflowerFree_two_iff (ℱ : Finset L) : ℱ.IsSunflowerFree 2 ↔ #ℱ ≤ 1 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ isSunflowerFree_of_card_lt (by omega)⟩
  by_contra! hlt
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp hlt
  exact h {x, y} (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩) (card_pair hxy)
    (by rw [coe_insert, coe_singleton]; exact Sunflower.isSunflower_pair x y)

/-- A finite family `ℱ` is `2`-sunflower-free if and only if `(ℱ : Set L).Subsingleton`. -/
theorem isSunflowerFree_two_iff_subsingleton (ℱ : Finset L) :
    ℱ.IsSunflowerFree 2 ↔ (ℱ : Set L).Subsingleton := by
  rw [isSunflowerFree_two_iff, card_le_one, Set.Subsingleton]; rfl

end SemilatticeInf

section SunflowerBridge

/-- For `1 ≤ r` and `1 ≤ k`, `Finset.partiteTransversalFamily r (k - 1)` is `k`-sunflower-free. -/
theorem partiteTransversalFamily_isSunflowerFree {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (PaperLib.Finset.partiteTransversalFamily r (k - 1)).IsSunflowerFree k := by
  rw [isSunflowerFree_iff_not_exists_sunflower]
  exact Nat.sub_add_cancel hk ▸ PaperLib.Finset.not_exists_sunflower_partiteTransversalFamily hr

/-- **Erdős–Rado Upper Bound for `k`-Sunflower-Free Families**: if `ℱ : Finset (Finset α)` is
`k`-sunflower-free and every member satisfies `#A ≤ r`, then `#ℱ ≤ (k - 1) ^ r * r!`. -/
theorem IsSunflowerFree.card_le_erdosRado {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k r : ℕ} (hℱ : ℱ.IsSunflowerFree k)
    (hr : ∀ A ∈ ℱ, #A ≤ r) : #ℱ ≤ (k - 1) ^ r * r.factorial := by
  by_contra! hlt
  obtain ⟨𝒮, h𝒮_sub, h𝒮_card, h𝒮_sun⟩ := PaperLib.Finset.exists_sunflower_of_card_lt hr hlt
  exact hℱ 𝒮 h𝒮_sub h𝒮_card h𝒮_sun

end SunflowerBridge

end Finset

/-! ### 2. Three-Set Sunflower Characterization -/

namespace Set

/-- Three pairwise distinct elements `x, y, z` of a meet-semilattice `L` form a sunflower
`{x, y, z}` if and only if `x ⊓ y = y ⊓ z ∧ y ⊓ z = z ⊓ x`. -/
theorem isSunflower_triple_iff_inf_eq {L : Type*} [SemilatticeInf L] {x y z : L}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    PaperLib.Sunflower.IsSunflower ({x, y, z} : Set L) ↔ x ⊓ y = y ⊓ z ∧ y ⊓ z = z ⊓ x := by
  rw [PaperLib.Sunflower.isSunflower_iff]
  refine ⟨fun ⟨c, hc⟩ ↦
    ⟨(hc (by simp) (by simp) hxy).trans (hc (by simp) (by simp) hyz).symm,
     (hc (by simp) (by simp) hyz).trans (hc (by simp) (by simp) hxz.symm).symm⟩,
    fun ⟨h12, h23⟩ ↦ ⟨x ⊓ y, ?_⟩⟩
  rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) huv <;> first
    | exact absurd rfl huv | rfl | exact inf_comm _ _ | exact h12.symm
    | exact (h12.trans h23).symm | exact (inf_comm _ _).trans h12.symm
    | exact (inf_comm _ _).trans (h12.trans h23).symm

/-- Three finite sets `X, Y, Z : Finset α` satisfy `X ∩ Y = Y ∩ Z ∧ Y ∩ Z = Z ∩ X` if and only if
no element `i : α` belongs to precisely two of `X, Y, Z`. -/
theorem inter_eq_inter_iff_not_exists_exactly_two {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    (X ∩ Y = Y ∩ Z ∧ Y ∩ Z = Z ∩ X) ↔
      ¬ ∃ i : α, (i ∈ X ∧ i ∈ Y ∧ i ∉ Z) ∨ (i ∈ Y ∧ i ∈ Z ∧ i ∉ X) ∨
        (i ∈ Z ∧ i ∈ X ∧ i ∉ Y) := by
  constructor
  · rintro ⟨hXY, hYZ⟩ ⟨i, hi | hi | hi⟩
    · exact hi.2.2 (Finset.mem_inter.mp (hXY ▸ Finset.mem_inter.mpr ⟨hi.1, hi.2.1⟩)).2
    · exact hi.2.2 (Finset.mem_inter.mp (hYZ ▸ Finset.mem_inter.mpr ⟨hi.1, hi.2.1⟩)).2
    · exact hi.2.2 (Finset.mem_inter.mp ((hXY.trans hYZ).symm ▸
        Finset.mem_inter.mpr ⟨hi.1, hi.2.1⟩)).2
  · intro hno; push Not at hno; refine ⟨?_, ?_⟩ <;> ext i <;> simp only [Finset.mem_inter]
    · exact ⟨fun ⟨hX, hY⟩ ↦ ⟨hY, (hno i).1 hX hY⟩, fun ⟨hY, hZ⟩ ↦ ⟨(hno i).2.1 hY hZ, hY⟩⟩
    · exact ⟨fun ⟨hY, hZ⟩ ↦ ⟨hZ, (hno i).2.1 hY hZ⟩, fun ⟨hZ, hX⟩ ↦ ⟨(hno i).2.2 hZ hX, hZ⟩⟩

/-- Three pairwise distinct finite sets `X, Y, Z : Finset α` form a sunflower `{X, Y, Z}` if and
only if `X ∩ Y = Y ∩ Z ∧ Y ∩ Z = Z ∩ X`. -/
theorem isSunflower_triple_iff_inter_eq {α : Type*} [DecidableEq α] {X Y Z : Finset α}
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    PaperLib.Sunflower.IsSunflower ({X, Y, Z} : Set (Finset α)) ↔
      X ∩ Y = Y ∩ Z ∧ Y ∩ Z = Z ∩ X :=
  isSunflower_triple_iff_inf_eq hXY hYZ hXZ

/-- **Three-Set Sunflower Characterization**: three pairwise distinct finite sets
`X, Y, Z : Finset α` form a sunflower `{X, Y, Z}` if and only if no element `i : α` belongs to
precisely two of `X, Y, Z`. -/
theorem isSunflower_triple_iff {α : Type*} [DecidableEq α] {X Y Z : Finset α}
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    PaperLib.Sunflower.IsSunflower ({X, Y, Z} : Set (Finset α)) ↔
      ¬ ∃ i : α, (i ∈ X ∧ i ∈ Y ∧ i ∉ Z) ∨ (i ∈ Y ∧ i ∈ Z ∧ i ∉ X) ∨
        (i ∈ Z ∧ i ∈ X ∧ i ∉ Y) :=
  (isSunflower_triple_iff_inter_eq hXY hYZ hXZ).trans
    (inter_eq_inter_iff_not_exists_exactly_two X Y Z)

end Set

namespace Finset

/-- In a `3`-sunflower-free family `ℱ : Finset (Finset α)`, any three pairwise distinct members
`X, Y, Z ∈ ℱ` admit an element `i : α` belonging to precisely two of `X, Y, Z`. -/
theorem IsSunflowerFree.exists_mem_exactly_two {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsSunflowerFree 3) {X Y Z : Finset α}
    (hX : X ∈ ℱ) (hY : Y ∈ ℱ) (hZ : Z ∈ ℱ)
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    ∃ i : α, (i ∈ X ∧ i ∈ Y ∧ i ∉ Z) ∨ (i ∈ Y ∧ i ∈ Z ∧ i ∉ X) ∨
      (i ∈ Z ∧ i ∈ X ∧ i ∉ Y) := by
  have hnot := hℱ {X, Y, Z}
    (insert_subset_iff.mpr ⟨hX, insert_subset_iff.mpr ⟨hY, singleton_subset_iff.mpr hZ⟩⟩)
    (by rw [card_insert_of_notMem (by simp [hXY, hXZ]), card_pair hYZ])
  rw [coe_insert, coe_insert, coe_singleton, Set.isSunflower_triple_iff hXY hYZ hXZ] at hnot
  push Not at hnot; exact hnot

/-! ### 3. Naslund–Sawin 3-Sunflower-Free Theorem -/

section NaslundSawin

private noncomputable def setInd {α : Type*} (A : Finset α) (i : α) : ℝ := by
  classical
  exact if i ∈ A then 1 else 0

private lemma setInd_mem {α : Type*} {A : Finset α} {i : α} (hi : i ∈ A) : setInd A i = 1 := by
  classical
  simp [setInd, hi]

private lemma setInd_notMem {α : Type*} {A : Finset α} {i : α} (hi : i ∉ A) :
    setInd A i = 0 := by
  classical
  simp [setInd, hi]

private lemma card_filter_card_le (α : Type*) [Fintype α] (m : ℕ) :
    (Finset.univ.filter fun J : Finset α ↦ #J ≤ m).card =
      ∑ j ∈ Finset.range (m + 1), (Fintype.card α).choose j := by
  classical
  let Jlow : Finset (Finset α) := Finset.univ.filter fun J : Finset α ↦ #J ≤ m
  rw [Finset.card_eq_sum_card_fiberwise (fun _ hJ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hJ).2))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilt : (Jlow.filter fun J ↦ #J = j) = (Finset.univ : Finset α).powersetCard j := by
    ext J; simp only [Jlow, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard_univ]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hj_le, h⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ]

private lemma sliceRank_sunflower_tensor {α : Type*} [Fintype α] (ℱ : Finset (Finset α)) :
    HasSliceRankLe
      (fun X Y Z : {A : Finset α // A ∈ ℱ} ↦
        ∏ i : α, ((2 : ℝ) - setInd X.1 i - setInd Y.1 i - setInd Z.1 i))
      (3 * ∑ j ∈ Finset.range (Fintype.card α / 3 + 1), (Fintype.card α).choose j) := by
  classical
  let I := {A : Finset α // A ∈ ℱ}
  let n : ℕ := Fintype.card α
  let part (k : Fin 4) (c : α → Fin 4) : Finset α := Finset.univ.filter fun i ↦ c i = k
  let Jlow : Finset (Finset α) := Finset.univ.filter fun J : Finset α ↦ #J ≤ n / 3
  let r : ℕ := #Jlow
  have hr_eq : r = ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := card_filter_card_le α (n / 3)
  -- Step 1: Partition 4-colorings `Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃)` by the first class of size `≤ n / 3`.
  let Ω : Finset (α → Fin 4) := Finset.univ
  let Ω₁ := Ω.filter fun c ↦ #(part 1 c) ≤ n / 3
  let Ω₂ := Ω.filter fun c ↦ ¬ (#(part 1 c) ≤ n / 3) ∧ #(part 2 c) ≤ n / 3
  let Ω₃ := Ω.filter fun c ↦ ¬ (#(part 1 c) ≤ n / 3) ∧ ¬ (#(part 2 c) ≤ n / 3)
  have hΩ₃_le : ∀ c ∈ Ω₃, #(part 3 c) ≤ n / 3 := fun c hc ↦ by
    have hcond := (Finset.mem_filter.mp hc).2
    have hdisj {a b : Fin 4} (hab : a ≠ b) : Disjoint (part a c) (part b c) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2)
    have htot : #(part 1 c) + #(part 2 c) + #(part 3 c) ≤ n := by
      rw [← Finset.card_union_of_disjoint (hdisj (by decide)), ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩)]
      exact (Finset.card_le_univ _).trans_eq Finset.card_univ
    omega
  have hΩ_union : Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃) := by
    ext c; simp only [Ω₁, Ω₂, Ω₃, Ω, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj₁ : Disjoint Ω₁ (Ω₂ ∪ Ω₃) := Finset.disjoint_left.mpr fun c h1 h23 ↦ by
    rcases Finset.mem_union.mp h23 with h2 | h3 <;>
      [exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2;
       exact (Finset.mem_filter.mp h3).2.1 (Finset.mem_filter.mp h1).2]
  have hdisj₂₃ : Disjoint Ω₂ Ω₃ := Finset.disjoint_left.mpr fun c h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  -- Step 2: Factor sums over each `Ωₖ` by fiber over `J = part k c ∈ Jlow`.
  let eJ : Fin r ≃ {J // J ∈ Jlow} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let mon : Finset α → I → ℝ := fun J A ↦ ∏ i ∈ J, (-setInd A.1 i)
  let cPow : (α → Fin 4) → ℝ := fun c ↦ (2 : ℝ) ^ #(part 0 c)
  have hfiber (P : Finset (α → Fin 4)) (q : (α → Fin 4) → Finset α)
      (hq : ∀ c ∈ P, q c ∈ Jlow) (u : I) (w f : (α → Fin 4) → ℝ)
      (hf : ∀ c, f c = mon (q c) u * w c) : ∑ c ∈ P, f c =
        ∑ a : Fin r, mon (eJ a).1 u * ∑ c ∈ P.filter (fun c ↦ q c = (eJ a).1), w c := by
    simp_rw [hf]
    rw [← Finset.sum_fiberwise_of_maps_to hq, ← Finset.sum_coe_sort Jlow, ← Equiv.sum_comp eJ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
  -- Step 3: Expand the product over `α → Fin 4` and assemble the slice decomposition.
  refine ⟨r, r, r, by rw [← hr_eq]; omega,
    (fun a X ↦ mon (eJ a).1 X), (fun a Y Z ↦ ∑ c ∈ Ω₁.filter (fun c ↦ part 1 c = (eJ a).1),
      cPow c * mon (part 2 c) Y * mon (part 3 c) Z),
    (fun b Y ↦ mon (eJ b).1 Y), (fun b X Z ↦ ∑ c ∈ Ω₂.filter (fun c ↦ part 2 c = (eJ b).1),
      cPow c * mon (part 1 c) X * mon (part 3 c) Z),
    (fun c Z ↦ mon (eJ c).1 Z), (fun c X Y ↦ ∑ d ∈ Ω₃.filter (fun d ↦ part 3 d = (eJ c).1),
      cPow d * mon (part 1 d) X * mon (part 2 d) Y), ?_⟩
  intro X Y Z; dsimp only
  let term : α → Fin 4 → ℝ := fun i k ↦ match k with
    | 0 => 2 | 1 => -setInd X.1 i | 2 => -setInd Y.1 i | 3 => -setInd Z.1 i
  have hT_expand :
      (∏ i : α, ((2 : ℝ) - setInd X.1 i - setInd Y.1 i - setInd Z.1 i)) =
        ∑ c ∈ Ω, cPow c * mon (part 1 c) X * mon (part 2 c) Y * mon (part 3 c) Z := by
    simp_rw [show ∀ i : α, (2 : ℝ) - setInd X.1 i - setInd Y.1 i - setInd Z.1 i =
      ∑ k : Fin 4, term i k by intro i; simp only [Fin.sum_univ_four, term]; ring]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsplit (i : α) : term i (c i) =
        (if c i = 0 then (2 : ℝ) else 1) * (if c i = 1 then -setInd X.1 i else 1) *
          (if c i = 2 then -setInd Y.1 i else 1) * (if c i = 3 then -setInd Z.1 i else 1) := by
      obtain ⟨k, hk⟩ : ∃ k, c i = k := ⟨_, rfl⟩; fin_cases k <;> simp [term, hk]
    simp_rw [hsplit, Finset.prod_mul_distrib, ← Finset.prod_filter]
    rw [show ∏ _i ∈ part 0 c, (2 : ℝ) = cPow c by simp [cPow, Finset.prod_const]]
  rw [hT_expand, hΩ_union, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂₃, ← add_assoc,
    hfiber Ω₁ (part 1) (fun c hc ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩) X
      (fun c ↦ cPow c * mon (part 2 c) Y * mon (part 3 c) Z) _ (fun _ ↦ by ring),
    hfiber Ω₂ (part 2) (fun c hc ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.2⟩) Y
      (fun c ↦ cPow c * mon (part 1 c) X * mon (part 3 c) Z) _ (fun _ ↦ by ring),
    hfiber Ω₃ (part 3) (fun c hc ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hΩ₃_le c hc⟩) Z
      (fun c ↦ cPow c * mon (part 1 c) X * mon (part 2 c) Y) _ (fun _ ↦ by ring)]

/-- **Naslund–Sawin Uniform Slice Bound**: if `ℱ : Finset (Finset α)` is `3`-sunflower-free and
every member has cardinality `s` on a finite ground type `α` of cardinality `n = Fintype.card α`,
then `#ℱ ≤ 3 * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j`. -/
theorem IsSunflowerFree.card_le_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsSunflowerFree 3) {s : ℕ}
    (hs : ∀ A ∈ ℱ, #A = s) :
    #ℱ ≤ 3 * ∑ j ∈ Finset.range (Fintype.card α / 3 + 1), (Fintype.card α).choose j := by
  classical
  let I := {A : Finset α // A ∈ ℱ}
  let T : I → I → I → ℝ :=
    fun X Y Z ↦ ∏ i : α, ((2 : ℝ) - setInd X.1 i - setInd Y.1 i - setInd Z.1 i)
  -- Step 1: Verify diagonal nonvanishing `T X X X = (-1)^s * 2^(n - s) ≠ 0`.
  have hdiag : ∀ X : I, T X X X ≠ 0 := fun X ↦ by
    have hprod : T X X X = (-1 : ℝ) ^ s * (2 : ℝ) ^ (Fintype.card α - s) := by
      dsimp only [T]
      rw [← Finset.prod_mul_prod_compl X.1, Finset.prod_congr rfl (fun i hi ↦
        show (2 : ℝ) - setInd X.1 i - setInd X.1 i - setInd X.1 i = -1 by
          rw [setInd_mem hi]; norm_num),
        Finset.prod_congr rfl (fun i hi ↦
          show (2 : ℝ) - setInd X.1 i - setInd X.1 i - setInd X.1 i = 2 by
            rw [setInd_notMem (Finset.mem_compl.mp hi)]; norm_num),
        Finset.prod_const, Finset.prod_const, Finset.card_compl, hs X.1 X.2]
    rw [hprod]; positivity
  -- Step 2: Verify off-diagonal vanishing using uniformity and `3`-sunflower-freeness.
  have hoff : ∀ X Y Z : I, T X Y Z ≠ 0 → X = Y ∧ Y = Z := fun X Y Z hne ↦ by
    have hnot2 : ∀ i : α,
        ¬ ((i ∈ X.1 ∧ i ∈ Y.1 ∧ i ∉ Z.1) ∨ (i ∈ Y.1 ∧ i ∈ Z.1 ∧ i ∉ X.1) ∨
          (i ∈ Z.1 ∧ i ∈ X.1 ∧ i ∉ Y.1)) := fun i hi ↦ by
      have hzero : (2 : ℝ) - setInd X.1 i - setInd Y.1 i - setInd Z.1 i = 0 := by
        rcases hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [setInd_mem h1, setInd_mem h2, setInd_notMem h3]; norm_num
        · rw [setInd_notMem h3, setInd_mem h1, setInd_mem h2]; norm_num
        · rw [setInd_mem h2, setInd_notMem h3, setInd_mem h1]; norm_num
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
    have hneq (A B : I) (hAB : A ≠ B) : ∃ i ∈ A.1, i ∉ B.1 := by
      by_contra! hsub
      exact hAB (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
        ((hs A.1 A.2).trans (hs B.1 B.2).symm).symm.le))
    by_cases hXY : X = Y
    · refine ⟨hXY, ?_⟩; by_contra hYZ
      obtain ⟨i, hiY, hiZ⟩ := hneq Y Z hYZ; exact hnot2 i (Or.inl ⟨hXY ▸ hiY, hiY, hiZ⟩)
    · exfalso; by_cases hYZ : Y = Z
      · obtain ⟨i, hiY, hiX⟩ := hneq Y X (Ne.symm hXY)
        exact hnot2 i (Or.inr (Or.inl ⟨hiY, hYZ ▸ hiY, hiX⟩))
      · by_cases hXZ : X = Z
        · obtain ⟨i, hiX, hiY⟩ := hneq X Y hXY
          exact hnot2 i (Or.inr (Or.inr ⟨hXZ ▸ hiX, hiX, hiY⟩))
        · obtain ⟨i, hi⟩ := hℱ.exists_mem_exactly_two X.2 Y.2 Z.2
            (fun h ↦ hXY (Subtype.ext h)) (fun h ↦ hYZ (Subtype.ext h))
            (fun h ↦ hXZ (Subtype.ext h))
          exact hnot2 i hi
  -- Step 3: Apply Tao's slice-rank diagonal lemma.
  simpa only [I, Fintype.card_coe] using (sliceRank_sunflower_tensor ℱ).diag_card_le hdiag hoff

/-- **Naslund–Sawin Uniform Slice Bound (`Set.Sized` form)**: specialization of
`Finset.IsSunflowerFree.card_le_of_card_eq` to `(ℱ : Set (Finset α)).Sized s`. -/
theorem IsSunflowerFree.card_le_of_sized {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsSunflowerFree 3) {s : ℕ}
    (hs : (ℱ : Set (Finset α)).Sized s) :
    #ℱ ≤ 3 * ∑ j ∈ Finset.range (Fintype.card α / 3 + 1), (Fintype.card α).choose j :=
  hℱ.card_le_of_card_eq fun _ hA ↦ hs hA

/-- **Chernoff Binomial Tail Bound at `n / 3`**: for every `n : ℕ`,
`(∑ j ∈ Finset.range (n / 3 + 1), n.choose j : ℝ) ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n`. -/
theorem sum_range_choose_div_three_le (n : ℕ) :
    (∑ j ∈ Finset.range (n / 3 + 1), n.choose j : ℝ) ≤
      (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n := by
  -- Step 1: Bound `1 ≤ 2 ^ (n / 3) * (1 / 2) ^ j` for `j ≤ n / 3`.
  have hterm : ∀ j ∈ Finset.range (n / 3 + 1),
      (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) * (1 / 2 : ℝ) ^ j := fun j hj ↦ by
    have hlt : j < n / 3 + 1 := Finset.mem_range.mp hj
    have hj_real : (j : ℝ) ≤ (n : ℝ) / 3 := by
      linarith [show 3 * (j : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 3 * j ≤ n)]
    have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by
      rw [← Real.rpow_natCast (2 : ℝ) j]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj_real
    calc (1 : ℝ) = (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 3) * (1 / 2 : ℝ) ^ j := by gcongr
  -- Step 2: Bound the weighted binomial tail by `(3 / 2) ^ n`.
  have hsum_tail : ∑ j ∈ Finset.range (n / 3 + 1), (n.choose j : ℝ) * (1 / 2 : ℝ) ^ j ≤
      (3 / 2 : ℝ) ^ n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show n / 3 + 1 ≤ n + 1 by omega))
      fun _ _ _ ↦ by positivity).trans_eq <| by
        rw [show (3 / 2 : ℝ) ^ n = (1 / 2 + 1 : ℝ) ^ n by norm_num, add_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Step 3: Combine `2 ^ (n / 3)` with `(3 / 2) ^ n` to obtain `(3 / 2 ^ (2 / 3)) ^ n`.
  have hbase : (2 : ℝ) ^ ((n : ℝ) / 3) * (3 / 2 : ℝ) ^ n =
      (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n := by
    have h2_third : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hfrac : (2 : ℝ) ^ ((1 : ℝ) / 3) * (3 / 2 : ℝ) = 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [eq_div_iff (by positivity)]
      linarith [show ((2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) * (3 / 2 : ℝ) = 3 by
        rw [h2_third]; norm_num]
    rw [show (2 : ℝ) ^ ((n : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ n by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) n, ← Real.rpow_mul (by norm_num)]
      congr 1; ring, ← mul_pow, hfrac]
  calc ∑ j ∈ Finset.range (n / 3 + 1), (n.choose j : ℝ)
      ≤ ∑ j ∈ Finset.range (n / 3 + 1),
          (n.choose j : ℝ) * ((2 : ℝ) ^ ((n : ℝ) / 3) * (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum fun j hj ↦ by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ ((n : ℝ) / 3) *
          ∑ j ∈ Finset.range (n / 3 + 1), (n.choose j : ℝ) * (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 3) * (3 / 2 : ℝ) ^ n := by gcongr
    _ = (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n := hbase

/-- **Naslund–Sawin Theorem (Binomial Bound)**: every `3`-sunflower-free family
`ℱ : Finset (Finset α)` on a finite ground type `α` of cardinality `n = Fintype.card α` satisfies
`#ℱ ≤ 3 * (n + 1) * ∑ j ∈ Finset.range (n / 3 + 1), n.choose j`. -/
theorem IsSunflowerFree.card_le_mul_sum_choose {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsSunflowerFree 3) :
    #ℱ ≤ 3 * (Fintype.card α + 1) *
      ∑ j ∈ Finset.range (Fintype.card α / 3 + 1), (Fintype.card α).choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (fun A _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A)))]
  calc ∑ s ∈ Finset.range (Fintype.card α + 1), #(ℱ.filter fun A ↦ #A = s)
      ≤ ∑ _s ∈ Finset.range (Fintype.card α + 1),
          3 * ∑ j ∈ Finset.range (Fintype.card α / 3 + 1), (Fintype.card α).choose j :=
        Finset.sum_le_sum fun _ _ ↦
          (hℱ.mono (Finset.filter_subset _ ℱ)).card_le_of_card_eq
            fun _ hA ↦ (Finset.mem_filter.mp hA).2
    _ = 3 * (Fintype.card α + 1) *
          ∑ j ∈ Finset.range (Fintype.card α / 3 + 1), (Fintype.card α).choose j := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- **Naslund–Sawin Theorem (Exponential Bound)**: every `3`-sunflower-free family
`ℱ : Finset (Finset α)` on a finite ground type `α` of cardinality `n = Fintype.card α` satisfies
`(#ℱ : ℝ) ≤ 3 * ((n : ℝ) + 1) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n`. -/
theorem IsSunflowerFree.card_le_exp {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsSunflowerFree 3) :
    (#ℱ : ℝ) ≤ 3 * ((Fintype.card α : ℝ) + 1) *
      (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ Fintype.card α := by
  have hnat : (#ℱ : ℝ) ≤ 3 * ((Fintype.card α : ℝ) + 1) *
      (∑ j ∈ Finset.range (Fintype.card α / 3 + 1), (Fintype.card α).choose j : ℝ) := by
    exact_mod_cast hℱ.card_le_mul_sum_choose
  exact hnat.trans (by gcongr; exact sum_range_choose_div_three_le (Fintype.card α))

/-- **Naslund–Sawin Theorem (Asymptotic Form)**: for every `ε > 0`, there exists `N₀ : ℕ` such
that every `3`-sunflower-free family `ℱ` on a finite ground type `α` with `N₀ ≤ Fintype.card α`
satisfies `(#ℱ : ℝ) ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ ((1 + ε) * (Fintype.card α : ℝ))`. -/
theorem exists_card_le_rpow_of_isSunflowerFree :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ (α : Type*) [Fintype α] [DecidableEq α],
      N₀ ≤ Fintype.card α → ∀ ℱ : Finset (Finset α), ℱ.IsSunflowerFree 3 →
        (#ℱ : ℝ) ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ ((1 + ε) * (Fintype.card α : ℝ)) := by
  intro ε hε
  -- Step 1: Establish `c > 1` and `δ := c ^ ε - 1 > 0`.
  let c : ℝ := 3 / (2 : ℝ) ^ ((2 : ℝ) / 3)
  have hc_gt_one : 1 < c := by
    have h2_lt : (2 : ℝ) ^ ((2 : ℝ) / 3) < 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) / 3 < 1)
    rw [one_lt_div (by positivity)]; linarith
  let δ : ℝ := c ^ ε - 1
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow hc_gt_one hε)
  refine ⟨Nat.ceil (12 / δ ^ 2) + 2, fun α _ _ hn ℱ hℱ ↦ ?_⟩
  set n : ℕ := Fintype.card α
  -- Step 2: Dominate `3 * (n + 1)` by `(c ^ ε) ^ n` using the quadratic term of `(1 + δ) ^ n`.
  have hpoly : 3 * ((n : ℝ) + 1) ≤ (c ^ ε) ^ n := by
    have hδ_mul : 12 ≤ ((n : ℝ) - 1) * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp <| by
      linarith [Nat.le_ceil (12 / δ ^ 2), show (Nat.ceil (12 / δ ^ 2) : ℝ) + 1 ≤ (n : ℝ) by
        exact_mod_cast (by omega : Nat.ceil (12 / δ ^ 2) + 1 ≤ n)]
    have hchoose : (n.choose 2 : ℝ) * δ ^ 2 ≤ (1 + δ) ^ n :=
      (Finset.single_le_sum (f := fun j ↦ δ ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 2 < n + 1))).trans_eq'
        (by ring) |>.trans_eq (by rw [← add_pow δ 1 n, add_comm])
    have hch_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hcast : 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
        exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      linarith
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    calc 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith
      _ = (n : ℝ) * 12 / 2 := by ring
      _ ≤ (n : ℝ) * (((n : ℝ) - 1) * δ ^ 2) / 2 := by gcongr
      _ = (n.choose 2 : ℝ) * δ ^ 2 := by rw [hch_eq]; ring
      _ ≤ (1 + δ) ^ n := hchoose
      _ = (c ^ ε) ^ n := by simp [δ]
  -- Step 3: Multiply by `c ^ n` and combine with `IsSunflowerFree.card_le_exp`.
  have hrpow : c ^ ((1 + ε) * (n : ℝ)) = (c ^ ε) ^ n * c ^ n := by
    rw [add_mul, one_mul, Real.rpow_add (by positivity), Real.rpow_natCast,
      ← Real.rpow_natCast (c ^ ε) n, ← Real.rpow_mul (by positivity), mul_comm ε n, mul_comm]
  calc (#ℱ : ℝ) ≤ 3 * ((n : ℝ) + 1) * c ^ n := hℱ.card_le_exp
    _ ≤ (c ^ ε) ^ n * c ^ n := by gcongr
    _ = c ^ ((1 + ε) * (n : ℝ)) := hrpow.symm

end NaslundSawin

/-! ### 4. Concrete `[Nontrivial]` Positive, Negative, and Sharpness Witnesses -/

section Witnesses

private lemma isSunflowerFree_three_of_forall_inter {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)}
    (h : ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ, A ≠ B → B ≠ C → A ≠ C → ¬ (A ∩ B = B ∩ C ∧ B ∩ C = C ∩ A)) :
    ℱ.IsSunflowerFree 3 := by
  intro 𝒮 h𝒮_sub h𝒮_card h𝒮_sun
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp h𝒮_card
  have hsun : Sunflower.IsSunflower ({A, B, C} : Set (Finset α)) := by
    simpa [coe_insert] using h𝒮_sun
  exact h A (h𝒮_sub (by simp)) B (h𝒮_sub (by simp)) C (h𝒮_sub (by simp)) hAB hBC hAC
    ((Set.isSunflower_triple_iff_inter_eq hAB hBC hAC).mp hsun)

/-- Positive uniform witness on `Fin 3`: `{{0, 1}, {1, 2}, {0, 2}}` is `3`-sunflower-free,
`2`-uniform, and has cardinality `3` on the `[Nontrivial]` carrier `Finset (Fin 3)`. -/
theorem isSunflowerFree_fin_three_triangle :
    let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
    Nontrivial (Finset (Fin 3)) ∧ #ℱ = 3 ∧ (∀ A ∈ ℱ, #A = 2) ∧ ℱ.IsSunflowerFree 3 :=
  ⟨⟨∅, {0}, by decide⟩, by decide, by decide, isSunflowerFree_three_of_forall_inter (by decide)⟩

/-- Negative witness on `Fin 3`: `{{0}, {1}, {2}}` is *not* `3`-sunflower-free because it is a
`3`-element pairwise disjoint family (sunflower with core `∅`). -/
theorem not_isSunflowerFree_fin_three_singletons :
    ¬ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))).IsSunflowerFree 3 := fun h ↦
  h _ Subset.rfl (by decide) <| by
    rw [coe_insert, coe_insert, coe_singleton]
    exact (Set.isSunflower_triple_iff_inter_eq (by decide) (by decide) (by decide)).mpr (by decide)

/-- Optimal non-uniform positive witness on `Fin 3`: `{∅, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}` is
`3`-sunflower-free, non-uniform, and has cardinality `5`. -/
theorem isSunflowerFree_fin_three_nonuniform_five :
    let ℱ : Finset (Finset (Fin 3)) := {∅, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
    Nontrivial (Finset (Fin 3)) ∧ #ℱ = 5 ∧ (∃ A ∈ ℱ, ∃ B ∈ ℱ, #A ≠ #B) ∧
      ℱ.IsSunflowerFree 3 :=
  ⟨⟨∅, {0}, by decide⟩, by decide, ⟨∅, by simp, {0, 1}, by simp, by decide⟩,
    isSunflowerFree_three_of_forall_inter (by decide)⟩

/-- Sharpness on `Fin 3`: every `3`-sunflower-free family `ℱ : Finset (Finset (Fin 3))` has
cardinality at most `5` (showing no cardinality-`6` witness exists on `Fin 3`). -/
theorem card_le_five_of_isSunflowerFree_fin_three {ℱ : Finset (Finset (Fin 3))}
    (hℱ : ℱ.IsSunflowerFree 3) : #ℱ ≤ 5 := by
  have hsun3 (a b c : Finset (Fin 3))
      (h : a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a ∩ b = b ∩ c ∧ b ∩ c = c ∩ a) :
      Sunflower.IsSunflower (({a, b, c} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) := by
    rw [coe_insert, coe_insert, coe_singleton]
    exact (Set.isSunflower_triple_iff_inter_eq h.1 h.2.1 h.2.2.1).mpr h.2.2.2
  by_cases hempty : ∅ ∈ ℱ
  · -- Case 1: `∅ ∈ ℱ`; no two members of `ℱ.erase ∅` can be disjoint.
    have hno_disj : ∀ A ∈ ℱ.erase ∅, ∀ B ∈ ℱ.erase ∅, ¬ Disjoint A B := fun A hA B hB hd ↦ by
      have hAn := (mem_erase.mp hA).1; have hBn := (mem_erase.mp hB).1
      have hAB : A ≠ B := fun h ↦ hAn (disjoint_self.mp (h ▸ hd))
      exact hℱ {∅, A, B} (insert_subset_iff.mpr ⟨hempty, insert_subset_iff.mpr
        ⟨mem_of_mem_erase hA, singleton_subset_iff.mpr (mem_of_mem_erase hB)⟩⟩)
        (by rw [card_insert_of_notMem (by simp [hAn.symm, hBn.symm]), card_pair hAB])
        (hsun3 ∅ A B ⟨hAn.symm, hAB, hBn.symm, by simp [disjoint_iff.mp hd]⟩)
    have hdisj : Disjoint (ℱ.erase ∅) ((ℱ.erase ∅).image compl) := by
      rw [disjoint_left]; rintro _ hA hAc; obtain ⟨C, hC, rfl⟩ := mem_image.mp hAc
      exact hno_disj Cᶜ hA C hC disjoint_compl_left
    have hle : #(ℱ.erase ∅ ∪ (ℱ.erase ∅).image compl) ≤
        #(Finset.univ : Finset (Finset (Fin 3))) := card_le_univ _
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ compl_injective] at hle
    linarith [card_erase_add_one hempty,
      show #(Finset.univ : Finset (Finset (Fin 3))) = 8 by decide]
  · -- Case 2: `∅ ∉ ℱ`; if `#ℱ ≥ 6`, at most one nonempty subset is omitted.
    by_contra! hgt
    have hdiff_card : #((Finset.univ : Finset (Finset (Fin 3))).erase ∅ \ ℱ) ≤ 1 := by
      have := card_sdiff_add_card_eq_card (subset_erase.mpr ⟨subset_univ ℱ, hempty⟩)
      have : #((Finset.univ : Finset (Finset (Fin 3))).erase ∅) = 7 := by decide
      omega
    obtain ⟨X, hX_sub⟩ := card_le_one_iff_subset_singleton.mp hdiff_card
    have hmiss (S : Finset (Finset (Fin 3))) (hS_ne : ∀ A ∈ S, A ≠ ∅) (hXS : X ∉ S) :
        S ⊆ ℱ := fun A hAS ↦ by
      by_contra hAℱ
      exact hXS ((mem_singleton.mp (hX_sub (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨hS_ne A hAS, mem_univ A⟩, hAℱ⟩))) ▸ hAS)
    have hdec : ∀ Y : Finset (Fin 3),
        Y ∉ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) ∨
        Y ∉ ({{0}, {0, 1}, {0, 2}} : Finset (Finset (Fin 3))) ∨
        Y ∉ ({{1}, {0, 1}, {1, 2}} : Finset (Finset (Fin 3))) ∨
        Y ∉ ({{2}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
    rcases hdec X with h0 | h1 | h2 | h3
    · exact not_isSunflowerFree_fin_three_singletons (hℱ.mono (hmiss _ (by decide) h0))
    · exact hℱ _ (hmiss _ (by decide) h1) (by decide) (hsun3 _ _ _ (by decide))
    · exact hℱ _ (hmiss _ (by decide) h2) (by decide) (hsun3 _ _ _ (by decide))
    · exact hℱ _ (hmiss _ (by decide) h3) (by decide) (hsun3 _ _ _ (by decide))

/-- Non-uniform positive witness of cardinality `6` on `Fin 4`:
`{∅, {0, 1}, {0, 2}, {1, 2}, {0, 1, 3}, {0, 2, 3}}` is `3`-sunflower-free and non-uniform. -/
theorem isSunflowerFree_fin_four_nonuniform_six :
    let ℱ : Finset (Finset (Fin 4)) := {∅, {0, 1}, {0, 2}, {1, 2}, {0, 1, 3}, {0, 2, 3}}
    Nontrivial (Finset (Fin 4)) ∧ #ℱ = 6 ∧ (∃ A ∈ ℱ, ∃ B ∈ ℱ, #A ≠ #B) ∧
      ℱ.IsSunflowerFree 3 :=
  ⟨⟨∅, {0}, by decide⟩, by decide, ⟨∅, by simp, {0, 1}, by simp, by decide⟩,
    isSunflowerFree_three_of_forall_inter (by decide)⟩

end Witnesses

end Finset
