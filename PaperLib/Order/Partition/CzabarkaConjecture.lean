/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Czabarka's Partition Erdős–Ko–Rado Conjecture

This module develops Czabarka's partition Erdős–Ko–Rado conjecture on pair-intersecting families
of `ℓ`-block partitions of a `v`-element finite set, together with lattice-theoretic
characterizations of pair-sharing, exact Stirling enumeration of extremal pair-stars,
unconditional boundary cases, and endpoint/super-quadratic sharpness witnesses, all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Pair-Sharing and Pair-Intersecting Families**: `PaperLib.Finpartition.SharesPair` asserts
   that two partitions `P, Q : Finpartition s` place some distinct pair `x ≠ y` in a common block
   of `P` and in a common block of `Q`, characterized lattice-theoretically by
   `SharesPair P Q ↔ ⊥ < P ⊓ Q` (`PaperLib.Finpartition.sharesPair_iff_bot_lt_inf`). A family
   `ℱ : Finset (Finpartition s)` satisfies `PaperLib.Finpartition.IsPairIntersecting` when every
   `P, Q ∈ ℱ` share a pair; the canonical trivial family `PaperLib.Finpartition.pairStar s ℓ x y`
   consists of all `ℓ`-block partitions of `s` placing `x` and `y` in a common block and has exact
   cardinality `(#s - 1).stirlingSecond ℓ` (`PaperLib.Finpartition.card_pairStar`), proved by
   contracting `{x, y}` onto `s.erase y`.
2. **Canonical Open Conjecture Predicates**: `PaperLib.Finpartition.CzabarkaConjectureAt v ℓ`
   bounds every pair-intersecting `ℓ`-block family on `Fin v` by `(v - 1).stirlingSecond ℓ`, and
   `PaperLib.Finpartition.CzabarkaConjecture` quantifies over the nontrivial regime `ℓ + 2 ≤ v` and
   `v + 1 ≤ 2 * ℓ`. Their uniqueness strengthenings
   `PaperLib.Finpartition.SharpCzabarkaConjectureAt` and
   `PaperLib.Finpartition.SharpCzabarkaConjecture` additionally characterize equality exclusively by
   `pairStar Finset.univ ℓ x y` (`x ≠ y`).
3. **Unconditional Base Cases and Sharpness Witnesses**:
   `PaperLib.Finpartition.czabarkaConjectureAt_of_lt`,
   `PaperLib.Finpartition.czabarkaConjectureAt_self`, and
   `PaperLib.Finpartition.sharpCzabarkaConjectureAt_sub_one` establish the boundary regimes
   `v < ℓ`, `ℓ = v`, and `ℓ = v - 1` (`3 ≤ v`) unconditionally under standard Lean axioms, while
   `PaperLib.Finpartition.not_czabarkaConjectureAt_four_two` exhibits a `5`-element `2`-block
   pair-intersecting family on `Fin 4` beating `(4 - 1).stirlingSecond 2 = 3` at `v = 2 * ℓ`, and
   `PaperLib.Finpartition.not_czabarkaConjectureAt_of_sq_lt` shows failure throughout the
   super-quadratic regime `2 ≤ ℓ` and `ℓ ^ 2 < v`.

## Main definitions

* `PaperLib.Finpartition.SharesPair`: pair-sharing relation on `Finpartition s`.
* `PaperLib.Finpartition.IsPairIntersecting`: pair-intersecting families of finite partitions.
* `PaperLib.Finpartition.pairStar`: the `ℓ`-block pair-star centered at `(x, y)`.
* `PaperLib.Finpartition.CzabarkaConjectureAt`, `PaperLib.Finpartition.CzabarkaConjecture`:
  Czabarka's partition Erdős–Ko–Rado conjecture at `(v, ℓ)` and across `ℓ + 2 ≤ v`, `v + 1 ≤ 2 * ℓ`.
* `PaperLib.Finpartition.SharpCzabarkaConjectureAt`,
  `PaperLib.Finpartition.SharpCzabarkaConjecture`: pair-star uniqueness strengthenings.

## Main results

* `PaperLib.Finpartition.sharesPair_iff_bot_lt_inf`,
  `PaperLib.Finpartition.sharesPair_self_iff_bot_lt`, `PaperLib.Finpartition.SharesPair.mono`:
  lattice meet characterization and monotonicity of pair-sharing.
* `PaperLib.Finpartition.isPairIntersecting_pairStar`, `PaperLib.Finpartition.card_pairStar`,
  `PaperLib.Finpartition.exists_isPairIntersecting_card_eq_stirlingSecond`: pair-intersection and
  exact Stirling enumeration `(#s - 1).stirlingSecond ℓ` of pair-stars.
* `PaperLib.Finpartition.czabarkaConjectureAt_of_lt`,
  `PaperLib.Finpartition.czabarkaConjectureAt_self`,
  `PaperLib.Finpartition.sharpCzabarkaConjectureAt_sub_one`,
  `PaperLib.Finpartition.czabarkaConjectureAt_sub_one`,
  `PaperLib.Finpartition.CzabarkaConjecture.czabarkaConjectureAt_of_le_two_mul`: unconditional
  boundary cases and extension across `v + 1 ≤ 2 * ℓ`.
* `PaperLib.Finpartition.not_czabarkaConjectureAt_four_two`,
  `PaperLib.Finpartition.not_sharpCzabarkaConjectureAt_four_two`,
  `PaperLib.Finpartition.not_czabarkaConjectureAt_of_sq_lt`: endpoint and super-quadratic
  counterexample witnesses.

## References

* P. L. Erdős and L. A. Székely, *Erdős–Ko–Rado theorems of higher order*, in *Numbers,
  Information and Complexity* (I. Althöfer et al., eds.), Kluwer Academic Publishers, Boston, 2000,
  pp. 117–124, `doi:10.1007/978-1-4757-6048-4_11`.
* K. Meagher and L. Moura, *Erdős–Ko–Rado theorems for uniform set-partition systems*, Electron. J.
  Combin. **12** (2005), Research Paper 40, `doi:10.37236/1937`.
* P. Erdős, C. Ko, and R. Rado, *Intersection theorems for systems of finite sets*, Q. J. Math.
  **12** (1961), 313–320, `doi:10.1093/qmath/12.1.313`.

## Tags

Finpartition, Erdős–Ko–Rado, Czabarka conjecture, Stirling numbers, pair-intersecting family
-/

public section

open Finpartition
open scoped Finset

namespace PaperLib.Finpartition

section SharesPair

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Two finite partitions `P` and `Q` of `s` **share a pair** if there exist distinct elements
`x ≠ y` belonging to a common block of `P` and also to a common block of `Q`. -/
@[expose]
def SharesPair (P Q : Finpartition s) : Prop :=
  ∃ x y : α, x ≠ y ∧ (∃ B ∈ P.parts, x ∈ B ∧ y ∈ B) ∧ (∃ C ∈ Q.parts, x ∈ C ∧ y ∈ C)

/-- Unfolding equality for `PaperLib.Finpartition.SharesPair`. -/
theorem sharesPair_def (P Q : Finpartition s) :
    SharesPair P Q =
      (∃ x y : α, x ≠ y ∧ (∃ B ∈ P.parts, x ∈ B ∧ y ∈ B) ∧ (∃ C ∈ Q.parts, x ∈ C ∧ y ∈ C)) :=
  rfl

/-- Logical characterization of `PaperLib.Finpartition.SharesPair`. -/
@[grind =]
theorem sharesPair_iff {P Q : Finpartition s} :
    SharesPair P Q ↔
      ∃ x y : α, x ≠ y ∧ (∃ B ∈ P.parts, x ∈ B ∧ y ∈ B) ∧ (∃ C ∈ Q.parts, x ∈ C ∧ y ∈ C) :=
  Iff.rfl

/-- Symmetry of `PaperLib.Finpartition.SharesPair`. -/
@[symm]
theorem SharesPair.symm {P Q : Finpartition s} (h : SharesPair P Q) : SharesPair Q P := by
  obtain ⟨x, y, hxy, hP, hQ⟩ := h
  exact ⟨x, y, hxy, hQ, hP⟩

/-- Commutativity of `PaperLib.Finpartition.SharesPair`. -/
theorem sharesPair_comm {P Q : Finpartition s} : SharesPair P Q ↔ SharesPair Q P :=
  ⟨SharesPair.symm, SharesPair.symm⟩

/-- Two finite partitions `P` and `Q` of `s` share a pair if and only if their common refinement
`P ⊓ Q` is strictly coarser than the discrete singleton partition `⊥`. -/
theorem sharesPair_iff_bot_lt_inf {P Q : Finpartition s} :
    SharesPair P Q ↔ ⊥ < P ⊓ Q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hxy, ⟨B, hB, hxB, hyB⟩, ⟨C, hC, hxC, hyC⟩⟩
    refine bot_lt_iff_ne_bot.mpr fun hbot ↦ hxy ?_
    have hx : x ∈ s := P.subset hB hxB
    have hy_inf : y ∈ (P ⊓ Q).part x := by
      rw [part_inf, P.part_eq_of_mem hB hxB, Q.part_eq_of_mem hC hxC]
      exact Finset.mem_inter.mpr ⟨hyB, hyC⟩
    rw [hbot, part_bot hx, Finset.mem_singleton] at hy_inf
    exact hy_inf.symm
  · intro hlt
    have hnot : ¬ ∀ D ∈ (P ⊓ Q).parts, #D = 1 :=
      eq_bot_iff_forall_card_eq_one.not.mp hlt.ne'
    push Not at hnot
    obtain ⟨D, hD, hDne⟩ := hnot
    have hD1 : 1 ≤ #D := ((P ⊓ Q).nonempty_of_mem_parts hD).card_pos
    obtain ⟨x, hxD, y, hyD, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #D)
    obtain ⟨⟨B, C⟩, hBC, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hD)
    obtain ⟨hB, hC⟩ := Finset.mem_product.mp hBC
    obtain ⟨hxB, hxC⟩ := Finset.mem_inter.mp hxD
    obtain ⟨hyB, hyC⟩ := Finset.mem_inter.mp hyD
    exact ⟨x, y, hxy, ⟨B, hB, hxB, hyB⟩, ⟨C, hC, hxC, hyC⟩⟩

/-- A finite partition `P` of `s` shares a pair with itself if and only if `⊥ < P` (i.e., `P` is
strictly coarser than the discrete singleton partition). -/
theorem sharesPair_self_iff_bot_lt {P : Finpartition s} :
    SharesPair P P ↔ ⊥ < P := by
  rw [sharesPair_iff_bot_lt_inf, inf_idem]

/-- Decidability of `PaperLib.Finpartition.SharesPair`. -/
instance instDecidableSharesPair (P Q : Finpartition s) : Decidable (SharesPair P Q) :=
  decidable_of_iff (P ⊓ Q ≠ ⊥) (sharesPair_iff_bot_lt_inf.trans bot_lt_iff_ne_bot).symm

/-- Upward monotonicity of `PaperLib.Finpartition.SharesPair` in the refinement order on
`Finpartition s`. -/
theorem SharesPair.mono {P₁ P₂ Q₁ Q₂ : Finpartition s} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂)
    (h : SharesPair P₁ Q₁) : SharesPair P₂ Q₂ :=
  sharesPair_iff_bot_lt_inf.mpr
    ((sharesPair_iff_bot_lt_inf.mp h).trans_le (inf_le_inf hP hQ))

end SharesPair

section PairIntersecting

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- A finite family `ℱ` of partitions of `s` is **pair-intersecting** if every two (not necessarily
distinct) members `P, Q ∈ ℱ` share an unordered pair of distinct elements in a common block. -/
@[expose]
def IsPairIntersecting (ℱ : Finset (Finpartition s)) : Prop :=
  ∀ P ∈ ℱ, ∀ Q ∈ ℱ, SharesPair P Q

/-- Unfolding equality for `PaperLib.Finpartition.IsPairIntersecting`. -/
theorem isPairIntersecting_def (ℱ : Finset (Finpartition s)) :
    IsPairIntersecting ℱ = (∀ P ∈ ℱ, ∀ Q ∈ ℱ, SharesPair P Q) :=
  rfl

/-- Logical characterization of `PaperLib.Finpartition.IsPairIntersecting`. -/
@[grind =]
theorem isPairIntersecting_iff {ℱ : Finset (Finpartition s)} :
    IsPairIntersecting ℱ ↔ ∀ P ∈ ℱ, ∀ Q ∈ ℱ, SharesPair P Q :=
  Iff.rfl

/-- Decidability of `PaperLib.Finpartition.IsPairIntersecting`. -/
instance instDecidableIsPairIntersecting (ℱ : Finset (Finpartition s)) :
    Decidable (IsPairIntersecting ℱ) :=
  decidable_of_iff (∀ P ∈ ℱ, ∀ Q ∈ ℱ, SharesPair P Q) isPairIntersecting_iff.symm

/-- The empty family of partitions is vacuously pair-intersecting. -/
theorem isPairIntersecting_empty : IsPairIntersecting (∅ : Finset (Finpartition s)) :=
  fun _ hP ↦ False.elim (Finset.notMem_empty _ hP)

/-- Downward monotonicity of `PaperLib.Finpartition.IsPairIntersecting` under subset inclusion. -/
theorem IsPairIntersecting.mono {ℱ 𝒢 : Finset (Finpartition s)} (hsub : ℱ ⊆ 𝒢)
    (h𝒢 : IsPairIntersecting 𝒢) : IsPairIntersecting ℱ :=
  fun P hP Q hQ ↦ h𝒢 P (hsub hP) Q (hsub hQ)

/-- Every member `P` of a pair-intersecting family `ℱ` satisfies `⊥ < P`. -/
theorem IsPairIntersecting.bot_lt_of_mem {ℱ : Finset (Finpartition s)}
    (hℱ : IsPairIntersecting ℱ) {P : Finpartition s} (hP : P ∈ ℱ) : ⊥ < P :=
  sharesPair_self_iff_bot_lt.mp (hℱ P hP P hP)

/-- The discrete singleton partition `⊥` never belongs to a pair-intersecting family. -/
theorem IsPairIntersecting.bot_notMem {ℱ : Finset (Finpartition s)}
    (hℱ : IsPairIntersecting ℱ) : (⊥ : Finpartition s) ∉ ℱ :=
  fun hbot ↦ lt_irrefl ⊥ (hℱ.bot_lt_of_mem hbot)

/-- The **pair-star** (trivial `2`-intersecting family) of `ℓ`-block partitions of `s` placing `x`
and `y` in a common block. -/
@[expose]
def pairStar (s : Finset α) (ℓ : ℕ) (x y : α) : Finset (Finpartition s) :=
  Finset.univ.filter fun P ↦ #P.parts = ℓ ∧ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B

/-- Unfolding equality for `PaperLib.Finpartition.pairStar`. -/
theorem pairStar_def (s : Finset α) (ℓ : ℕ) (x y : α) :
    pairStar s ℓ x y =
      Finset.univ.filter fun P ↦ #P.parts = ℓ ∧ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B :=
  rfl

/-- Membership characterization for `PaperLib.Finpartition.pairStar`. -/
@[grind =]
theorem mem_pairStar_iff {s : Finset α} {ℓ : ℕ} {x y : α} {P : Finpartition s} :
    P ∈ pairStar s ℓ x y ↔ #P.parts = ℓ ∧ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B := by
  simp [pairStar_def]

/-- Every member of `pairStar s ℓ x y` has exactly `ℓ` blocks. -/
theorem card_parts_of_mem_pairStar {ℓ : ℕ} {x y : α} {P : Finpartition s}
    (hP : P ∈ pairStar s ℓ x y) : #P.parts = ℓ :=
  (mem_pairStar_iff.mp hP).1

/-- Symmetry of `PaperLib.Finpartition.pairStar` in the pair `(x, y)`. -/
theorem pairStar_comm (s : Finset α) (ℓ : ℕ) (x y : α) :
    pairStar s ℓ x y = pairStar s ℓ y x := by
  ext P
  simp only [mem_pairStar_iff]
  exact and_congr_right' (exists_congr fun _ ↦ and_congr_right' and_comm)

/-- For distinct elements `x ≠ y`, `pairStar s ℓ x y` is a pair-intersecting family. -/
theorem isPairIntersecting_pairStar (s : Finset α) (ℓ : ℕ) {x y : α} (hxy : x ≠ y) :
    IsPairIntersecting (pairStar s ℓ x y) := by
  intro P hP Q hQ
  exact ⟨x, y, hxy, (mem_pairStar_iff.mp hP).2, (mem_pairStar_iff.mp hQ).2⟩

private def expandPair {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (Q : Finpartition (s.erase y)) : Finpartition s where
  parts := insert (insert y (Q.part x)) (Q.parts.erase (Q.part x))
  supIndep := by
    have hC : Q.part x ∈ Q.parts := Q.part_mem.mpr (Finset.mem_erase.mpr ⟨hxy, hx⟩)
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨Q.disjoint.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)), fun D hD _ ↦ ?_⟩
    obtain ⟨hDC, hDQ⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hD)
    exact Finset.disjoint_insert_left.mpr
      ⟨fun hyD ↦ Finset.notMem_erase y s (Q.le hDQ hyD), Q.disjoint hC hDQ hDC.symm⟩
  sup_parts := by
    have hC : Q.part x ∈ Q.parts := Q.part_mem.mpr (Finset.mem_erase.mpr ⟨hxy, hx⟩)
    calc
      (insert (insert y (Q.part x)) (Q.parts.erase (Q.part x))).sup id
          = insert y (Q.part x) ⊔ (Q.parts.erase (Q.part x)).sup id := Finset.sup_insert
      _ = insert y (Q.part x ⊔ (Q.parts.erase (Q.part x)).sup id) := Finset.insert_union y _ _
      _ = insert y ((insert (Q.part x) (Q.parts.erase (Q.part x))).sup id) := by
          rw [Finset.sup_insert]; rfl
      _ = s := by rw [Finset.insert_erase hC, Q.sup_parts, Finset.insert_erase hy]
  bot_notMem := by
    rw [Finset.mem_insert]
    rintro (h | h)
    exacts [Finset.insert_ne_empty y _ h.symm, Q.bot_notMem (Finset.mem_of_mem_erase h)]

private theorem card_parts_expandPair {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) (Q : Finpartition (s.erase y)) :
    #(expandPair hx hy hxy Q).parts = #Q.parts := by
  have hC : Q.part x ∈ Q.parts := Q.part_mem.mpr (Finset.mem_erase.mpr ⟨hxy, hx⟩)
  have hnotMem : insert y (Q.part x) ∉ Q.parts.erase (Q.part x) := fun h ↦
    Finset.notMem_erase y s (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self y _))
  change #(insert (insert y (Q.part x)) (Q.parts.erase (Q.part x))) = #Q.parts
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_erase_add_one hC]

private theorem restrict_expandPair {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) (Q : Finpartition (s.erase y)) :
    (expandPair hx hy hxy Q).restrict (Finset.erase_subset y s) = Q := by
  have hC : Q.part x ∈ Q.parts := Q.part_mem.mpr (Finset.mem_erase.mpr ⟨hxy, hx⟩)
  ext B
  rw [parts_restrict]
  change B ∈ ((insert (insert y (Q.part x)) (Q.parts.erase (Q.part x))).image
    (· ⊓ s.erase y)).erase ⊥ ↔ B ∈ Q.parts
  rw [Finset.image_insert]
  have hC_inter : insert y (Q.part x) ⊓ s.erase y = Q.part x := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hz, hzs⟩ ↦ hz.resolve_left fun hzy ↦ Finset.notMem_erase y s (hzy ▸ hzs),
      fun hzQ ↦ ⟨Or.inr hzQ, Q.le hC hzQ⟩⟩
  have herase_img : (Q.parts.erase (Q.part x)).image (· ⊓ s.erase y) =
      Q.parts.erase (Q.part x) :=
    (Finset.image_congr fun D hD ↦
      Finset.inter_eq_left.mpr (Q.le (Finset.mem_of_mem_erase hD))).trans Finset.image_id
  rw [hC_inter, herase_img, Finset.insert_erase hC, Finset.erase_eq_of_notMem Q.bot_notMem]

/-- Contracting `{x, y}` (`x, y ∈ s`, `x ≠ y`) into a single element establishes a bijection
between `pairStar s ℓ x y` and the `ℓ`-block partitions of `s.erase y`, giving exact cardinality
`(#s - 1).stirlingSecond ℓ`. -/
theorem card_pairStar {s : Finset α} (ℓ : ℕ) {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    #(pairStar s ℓ x y) = (#s - 1).stirlingSecond ℓ := by
  have hstirl : #{Q : Finpartition (s.erase y) | #Q.parts = ℓ} = (#s - 1).stirlingSecond ℓ := by
    rw [card_filter_card_parts_eq, Finset.card_erase_of_mem hy]
  rw [← hstirl]
  symm
  refine Finset.card_bij (fun Q _ ↦ expandPair hx hy hxy Q) ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    rw [mem_pairStar_iff, card_parts_expandPair hx hy hxy Q]
    refine ⟨hQ.2, insert y (Q.part x), Finset.mem_insert_self _ _, ?_,
      Finset.mem_insert_self y _⟩
    exact Finset.mem_insert_of_mem (Q.mem_part (Finset.mem_erase.mpr ⟨hxy, hx⟩))
  · intro Q₁ _ Q₂ _ hEq
    exact (restrict_expandPair hx hy hxy Q₁).symm.trans
      ((congrArg (fun P ↦ P.restrict (Finset.erase_subset y s)) hEq).trans
        (restrict_expandPair hx hy hxy Q₂))
  · intro P hP
    obtain ⟨hPℓ, B, hB, hxB, hyB⟩ := mem_pairStar_iff.mp hP
    let Q : Finpartition (s.erase y) := P.restrict (Finset.erase_subset y s)
    let C : Finset α := B.erase y
    have hxC : x ∈ C := Finset.mem_erase.mpr ⟨hxy, hxB⟩
    have hC_ne : C ≠ ∅ := Finset.ne_empty_of_mem hxC
    have hBC_inter : B ∩ s.erase y = C := by
      ext z
      simp only [C, Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hzB, hzy, _⟩ ↦ ⟨hzy, hzB⟩, fun ⟨hzy, hzB⟩ ↦ ⟨hzB, hzy, P.subset hB hzB⟩⟩
    have hD_sub : ∀ {D : Finset α}, D ∈ P.parts → D ≠ B → D ⊆ s.erase y := fun hD hDB z hzD ↦
      Finset.mem_erase.mpr ⟨fun hzy ↦ hDB (P.eq_of_mem_parts hD hB (hzy ▸ hzD) hyB),
        P.subset hD hzD⟩
    have hQ_parts : Q.parts = insert C (P.parts.erase B) := by
      ext D
      simp only [Q, parts_restrict, Finset.bot_eq_empty, Finset.mem_erase,
        Finset.mem_image, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, E, hE, rfl⟩
        rcases eq_or_ne E B with rfl | hEB
        · exact Or.inl hBC_inter
        · rw [Finset.inter_eq_left.mpr (hD_sub hE hEB)]
          exact Or.inr ⟨hEB, hE⟩
      · rintro (rfl | ⟨hDB, hDP⟩)
        · exact ⟨hC_ne, B, hB, hBC_inter⟩
        · exact ⟨P.ne_empty hDP, D, hDP, Finset.inter_eq_left.mpr (hD_sub hDP hDB)⟩
    have hC_mem : C ∈ Q.parts := hQ_parts ▸ Finset.mem_insert_self C _
    have hC_notMem : C ∉ P.parts.erase B := fun hCm ↦ by
      obtain ⟨hCB, hCP⟩ := Finset.mem_erase.mp hCm
      exact hCB (P.eq_of_mem_parts hCP hB hxC hxB)
    have hQ_card : #Q.parts = ℓ := by
      rw [hQ_parts, Finset.card_insert_of_notMem hC_notMem, Finset.card_erase_add_one hB, hPℓ]
    have hQ_part : Q.part x = C := Q.part_eq_of_mem hC_mem hxC
    refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ_card⟩, _root_.Finpartition.ext ?_⟩
    change insert (insert y (Q.part x)) (Q.parts.erase (Q.part x)) = P.parts
    rw [hQ_part, hQ_parts, Finset.erase_insert hC_notMem, Finset.insert_erase hyB,
      Finset.insert_erase hB]

/-- Exact cardinality of `pairStar Finset.univ ℓ x y` on `Fin v` for `x ≠ y`. -/
theorem card_pairStar_univ_fin {v : ℕ} (ℓ : ℕ) {x y : Fin v} (hxy : x ≠ y) :
    #(pairStar (Finset.univ : Finset (Fin v)) ℓ x y) = (v - 1).stirlingSecond ℓ := by
  simpa using card_pairStar (s := (Finset.univ : Finset (Fin v))) ℓ
    (Finset.mem_univ x) (Finset.mem_univ y) hxy

/-- Whenever `2 ≤ v`, there exists an `ℓ`-block pair-intersecting family of partitions of `Fin v`
attaining cardinality `(v - 1).stirlingSecond ℓ`. -/
theorem exists_isPairIntersecting_card_eq_stirlingSecond {v : ℕ} (hv : 2 ≤ v) (ℓ : ℕ) :
    ∃ ℱ : Finset (Finpartition (Finset.univ : Finset (Fin v))),
      (∀ P ∈ ℱ, #P.parts = ℓ) ∧ IsPairIntersecting ℱ ∧ #ℱ = (v - 1).stirlingSecond ℓ := by
  let x : Fin v := ⟨0, by omega⟩
  let y : Fin v := ⟨1, by omega⟩
  have hxy : x ≠ y := by simp [x, y, Fin.ext_iff]
  exact ⟨pairStar Finset.univ ℓ x y, fun _ hP ↦ card_parts_of_mem_pairStar hP,
    isPairIntersecting_pairStar Finset.univ ℓ hxy, card_pairStar_univ_fin ℓ hxy⟩

end PairIntersecting

section ConjectureDefs

/-- **Czabarka's Conjecture at parameters `(v, ℓ)`** (Erdős–Székely 2000, crediting Éva Czabarka):
every pair-intersecting family `ℱ` of `ℓ`-block partitions of `Fin v` has cardinality at most
`(v - 1).stirlingSecond ℓ`. -/
@[expose]
def CzabarkaConjectureAt (v ℓ : ℕ) : Prop :=
  ∀ ℱ : Finset (Finpartition (Finset.univ : Finset (Fin v))),
    (∀ P ∈ ℱ, #P.parts = ℓ) → IsPairIntersecting ℱ → #ℱ ≤ (v - 1).stirlingSecond ℓ

/-- Unfolding equality for `PaperLib.Finpartition.CzabarkaConjectureAt`. -/
theorem czabarkaConjectureAt_def (v ℓ : ℕ) :
    CzabarkaConjectureAt v ℓ =
      (∀ ℱ : Finset (Finpartition (Finset.univ : Finset (Fin v))),
        (∀ P ∈ ℱ, #P.parts = ℓ) → IsPairIntersecting ℱ → #ℱ ≤ (v - 1).stirlingSecond ℓ) :=
  rfl

/-- Logical characterization of `PaperLib.Finpartition.CzabarkaConjectureAt`. -/
@[grind =]
theorem czabarkaConjectureAt_iff (v ℓ : ℕ) :
    CzabarkaConjectureAt v ℓ ↔
      ∀ ℱ : Finset (Finpartition (Finset.univ : Finset (Fin v))),
        (∀ P ∈ ℱ, #P.parts = ℓ) → IsPairIntersecting ℱ → #ℱ ≤ (v - 1).stirlingSecond ℓ :=
  Iff.rfl

/-- **Czabarka's Partition Erdős–Ko–Rado Conjecture** (Erdős–Székely 2000, crediting Éva Czabarka):
for all `v, ℓ : ℕ` with `ℓ + 2 ≤ v` and `v + 1 ≤ 2 * ℓ`, every pair-intersecting family of
`ℓ`-block partitions of `Fin v` has cardinality at most `(v - 1).stirlingSecond ℓ`. -/
@[expose]
def CzabarkaConjecture : Prop :=
  ∀ v ℓ : ℕ, ℓ + 2 ≤ v → v + 1 ≤ 2 * ℓ → CzabarkaConjectureAt v ℓ

/-- Unfolding equality for `PaperLib.Finpartition.CzabarkaConjecture`. -/
theorem czabarkaConjecture_def :
    CzabarkaConjecture = (∀ v ℓ : ℕ, ℓ + 2 ≤ v → v + 1 ≤ 2 * ℓ → CzabarkaConjectureAt v ℓ) :=
  rfl

/-- Logical characterization of `PaperLib.Finpartition.CzabarkaConjecture`. -/
@[grind =]
theorem czabarkaConjecture_iff :
    CzabarkaConjecture ↔ ∀ v ℓ : ℕ, ℓ + 2 ≤ v → v + 1 ≤ 2 * ℓ → CzabarkaConjectureAt v ℓ :=
  Iff.rfl

/-- **Sharp Czabarka Conjecture at parameters `(v, ℓ)`** (pair-star uniqueness strengthening of
Erdős–Székely 2000): every pair-intersecting family `ℱ` of `ℓ`-block partitions of `Fin v` has
cardinality at most `(v - 1).stirlingSecond ℓ`, with equality if and only if
`ℱ = pairStar Finset.univ ℓ x y` for some distinct pair `x ≠ y` in `Fin v`. -/
@[expose]
def SharpCzabarkaConjectureAt (v ℓ : ℕ) : Prop :=
  ∀ ℱ : Finset (Finpartition (Finset.univ : Finset (Fin v))),
    (∀ P ∈ ℱ, #P.parts = ℓ) → IsPairIntersecting ℱ →
      #ℱ ≤ (v - 1).stirlingSecond ℓ ∧
        (#ℱ = (v - 1).stirlingSecond ℓ ↔ ∃ x y : Fin v, x ≠ y ∧ ℱ = pairStar Finset.univ ℓ x y)

/-- Unfolding equality for `PaperLib.Finpartition.SharpCzabarkaConjectureAt`. -/
theorem sharpCzabarkaConjectureAt_def (v ℓ : ℕ) :
    SharpCzabarkaConjectureAt v ℓ =
      (∀ ℱ : Finset (Finpartition (Finset.univ : Finset (Fin v))),
        (∀ P ∈ ℱ, #P.parts = ℓ) → IsPairIntersecting ℱ →
          #ℱ ≤ (v - 1).stirlingSecond ℓ ∧
            (#ℱ = (v - 1).stirlingSecond ℓ ↔
              ∃ x y : Fin v, x ≠ y ∧ ℱ = pairStar Finset.univ ℓ x y)) :=
  rfl

/-- Logical characterization of `PaperLib.Finpartition.SharpCzabarkaConjectureAt`. -/
@[grind =]
theorem sharpCzabarkaConjectureAt_iff (v ℓ : ℕ) :
    SharpCzabarkaConjectureAt v ℓ ↔
      ∀ ℱ : Finset (Finpartition (Finset.univ : Finset (Fin v))),
        (∀ P ∈ ℱ, #P.parts = ℓ) → IsPairIntersecting ℱ →
          #ℱ ≤ (v - 1).stirlingSecond ℓ ∧
            (#ℱ = (v - 1).stirlingSecond ℓ ↔
              ∃ x y : Fin v, x ≠ y ∧ ℱ = pairStar Finset.univ ℓ x y) :=
  Iff.rfl

/-- `SharpCzabarkaConjectureAt v ℓ` implies `CzabarkaConjectureAt v ℓ`. -/
theorem SharpCzabarkaConjectureAt.czabarkaConjectureAt {v ℓ : ℕ}
    (h : SharpCzabarkaConjectureAt v ℓ) : CzabarkaConjectureAt v ℓ :=
  fun ℱ hℓ hI ↦ (h ℱ hℓ hI).1

/-- **Sharp Czabarka Partition Erdős–Ko–Rado Conjecture** (pair-star uniqueness strengthening of
Erdős–Székely 2000): for all `v, ℓ : ℕ` with `ℓ + 2 ≤ v` and `v + 1 ≤ 2 * ℓ`,
`SharpCzabarkaConjectureAt v ℓ` holds. -/
@[expose]
def SharpCzabarkaConjecture : Prop :=
  ∀ v ℓ : ℕ, ℓ + 2 ≤ v → v + 1 ≤ 2 * ℓ → SharpCzabarkaConjectureAt v ℓ

/-- Unfolding equality for `PaperLib.Finpartition.SharpCzabarkaConjecture`. -/
theorem sharpCzabarkaConjecture_def :
    SharpCzabarkaConjecture =
      (∀ v ℓ : ℕ, ℓ + 2 ≤ v → v + 1 ≤ 2 * ℓ → SharpCzabarkaConjectureAt v ℓ) :=
  rfl

/-- Logical characterization of `PaperLib.Finpartition.SharpCzabarkaConjecture`. -/
@[grind =]
theorem sharpCzabarkaConjecture_iff :
    SharpCzabarkaConjecture ↔
      ∀ v ℓ : ℕ, ℓ + 2 ≤ v → v + 1 ≤ 2 * ℓ → SharpCzabarkaConjectureAt v ℓ :=
  Iff.rfl

/-- `SharpCzabarkaConjecture` implies `CzabarkaConjecture`. -/
theorem SharpCzabarkaConjecture.czabarkaConjecture (h : SharpCzabarkaConjecture) :
    CzabarkaConjecture :=
  fun v ℓ hv hℓ ↦ (h v ℓ hv hℓ).czabarkaConjectureAt

end ConjectureDefs

section BaseCases

/-- Boundary case `v < ℓ`: no partition of `Fin v` has strictly more than `v` blocks, so every
`ℓ`-block family is empty. -/
theorem czabarkaConjectureAt_of_lt {v ℓ : ℕ} (hvℓ : v < ℓ) :
    CzabarkaConjectureAt v ℓ := by
  intro ℱ hℓ _
  have hemp : ℱ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
    have hle : #P.parts ≤ v := by simpa using P.card_parts_le_card
    have heq : #P.parts = ℓ := hℓ P hP
    omega
  simp [hemp]

/-- Boundary case `ℓ = v`: the unique `v`-block partition of `Fin v` is the discrete partition `⊥`,
which does not share a pair with itself, forcing `ℱ = ∅`. -/
theorem czabarkaConjectureAt_self (v : ℕ) : CzabarkaConjectureAt v v := by
  intro ℱ hℓ hI
  have hemp : ℱ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
    have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin v))) = P :=
      eq_of_le_of_card_parts_le bot_le (by simp [hℓ P hP])
    exact hI.bot_notMem (hbot ▸ hP)
  simp [hemp]

private theorem card_parts_pairPartition {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}
    (hxy : x ≠ y) (hsub : ({x, y} : Finset α) ⊆ s) :
    #(pairPartition s x y hsub).parts = #s - 1 := by
  have hx : x ∈ s := hsub (Finset.mem_insert_self x {y})
  have hy : y ∈ s := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  have hpair_card : #({x, y} : Finset α) = 2 := Finset.card_pair hxy
  have hs_ge : 2 ≤ #s := hpair_card ▸ Finset.card_le_card hsub
  obtain ⟨Q, hQ⟩ : (pairStar s (#s - 1) x y).Nonempty := by
    rw [← Finset.card_pos, card_pairStar (#s - 1) hx hy hxy, Nat.stirlingSecond_self]
    exact Nat.one_pos
  obtain ⟨hQcard, B, hB, hxB, hyB⟩ := mem_pairStar_iff.mp hQ
  have hy_part : y ∈ Q.part x := by rwa [Q.part_eq_of_mem hB hxB]
  have hle : pairPartition s x y hsub ≤ Q := pairPartition_le hy_part
  have hge : #s - 1 ≤ #(pairPartition s x y hsub).parts := hQcard ▸ card_mono hle
  have hlt : #(pairPartition s x y hsub).parts < #s := by
    have hbot_lt : ⊥ < pairPartition s x y hsub :=
      bot_lt_iff_ne_bot.mpr (pairPartition_ne_bot hxy)
    have hne : #(pairPartition s x y hsub).parts ≠ #s := fun heq ↦
      hbot_lt.ne (eq_of_le_of_card_parts_le bot_le (by rw [card_bot, heq]))
    have hle_s : #(pairPartition s x y hsub).parts ≤ #s :=
      (pairPartition s x y hsub).card_parts_le_card
    omega
  omega

/-- Every finite partition `P` of `s` with `#P.parts + 1 = #s` placing distinct elements `x ≠ y`
in a common block `B ∈ P.parts` equals `pairPartition s x y` (`{x, y}` and `#s - 2` singletons). -/
theorem eq_pairPartition_of_card_parts_add_one {α : Type*} [DecidableEq α] {s : Finset α}
    {P : Finpartition s} (hcard : #P.parts + 1 = #s) {x y : α} (hxy : x ≠ y)
    {B : Finset α} (hB : B ∈ P.parts) (hxB : x ∈ B) (hyB : y ∈ B) :
    P = pairPartition s x y
      (Finset.insert_subset (P.subset hB hxB)
        (Finset.singleton_subset_iff.mpr (P.subset hB hyB))) := by
  set hsub : ({x, y} : Finset α) ⊆ s :=
    Finset.insert_subset (P.subset hB hxB) (Finset.singleton_subset_iff.mpr (P.subset hB hyB))
  have hy_part : y ∈ P.part x := by rwa [P.part_eq_of_mem hB hxB]
  have hle : pairPartition s x y hsub ≤ P := pairPartition_le hy_part
  have hp_card : #(pairPartition s x y hsub).parts = #P.parts := by
    rw [card_parts_pairPartition hxy hsub]
    omega
  exact (eq_of_le_of_card_parts_le hle hp_card.le).symm

/-- For distinct `x, y ∈ s`, `pairStar s (#s - 1) x y` equals `{pairPartition s x y _}`. -/
theorem pairStar_sub_one_eq_singleton {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    pairStar s (#s - 1) x y =
      {pairPartition s x y (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))} := by
  set hsub : ({x, y} : Finset α) ⊆ s :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hpair_card : #({x, y} : Finset α) = 2 := Finset.card_pair hxy
  have hs_ge : 2 ≤ #s := hpair_card ▸ Finset.card_le_card hsub
  ext P
  simp only [mem_pairStar_iff, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨hPcard, B, hB, hxB, hyB⟩
    exact eq_pairPartition_of_card_parts_add_one (by omega) hxy hB hxB hyB
  · rintro rfl
    exact ⟨card_parts_pairPartition hxy hsub, {x, y},
      mem_parts_pairPartition.mpr (Or.inl rfl),
      Finset.mem_insert_self x _, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩

/-- Unconditional uniqueness base case `ℓ = v - 1` (`3 ≤ v`): every `(v - 1)`-block partition of
`Fin v` consists of a unique doubleton `{x, y}` and `v - 2` singletons, so every nonempty
pair-intersecting `(v - 1)`-block family has cardinality `1 = (v - 1).stirlingSecond (v - 1)` and
coincides with `pairStar Finset.univ (v - 1) x y`. -/
theorem sharpCzabarkaConjectureAt_sub_one {v : ℕ} (hv : 3 ≤ v) :
    SharpCzabarkaConjectureAt v (v - 1) := by
  intro ℱ hℓ hI
  have hstirl : (v - 1).stirlingSecond (v - 1) = 1 := Nat.stirlingSecond_self (v - 1)
  rw [hstirl]
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · refine ⟨by simp, ⟨by simp, ?_⟩⟩
    rintro ⟨x, y, hxy, hemp⟩
    have hcard := congrArg Finset.card hemp
    rw [Finset.card_empty, card_pairStar_univ_fin (v - 1) hxy, hstirl] at hcard
    exact absurd hcard (by decide)
  · obtain ⟨x, y, hxy, ⟨B₀, hB₀, hxB₀, hyB₀⟩, -⟩ := hI P₀ hP₀ P₀ hP₀
    have hP₀_card : #P₀.parts + 1 = #(Finset.univ : Finset (Fin v)) := by
      rw [hℓ P₀ hP₀, Finset.card_univ, Fintype.card_fin]
      omega
    have hP₀_eq : P₀ = pairPartition Finset.univ x y (Finset.subset_univ _) :=
      eq_pairPartition_of_card_parts_add_one hP₀_card hxy hB₀ hxB₀ hyB₀
    have hstar : pairStar (Finset.univ : Finset (Fin v)) (v - 1) x y = {P₀} := by
      have hs := pairStar_sub_one_eq_singleton (s := (Finset.univ : Finset (Fin v)))
        (Finset.mem_univ x) (Finset.mem_univ y) hxy
      simpa [Finset.card_univ, Fintype.card_fin, ← hP₀_eq] using hs
    have hsub : ℱ ⊆ {P₀} := by
      intro Q hQ
      obtain ⟨a, c, hac, ⟨B, hB, haB, hcB⟩, ⟨C, hC, haC, hcC⟩⟩ := hI P₀ hP₀ Q hQ
      rw [hP₀_eq] at hB
      have hBxy : B = {x, y} := eq_pair_of_mem_parts_pairPartition hB haB hcB hac
      have hac_sub : ({a, c} : Finset (Fin v)) ⊆ {x, y} :=
        hBxy ▸ Finset.insert_subset haB (Finset.singleton_subset_iff.mpr hcB)
      have hac_eq : ({a, c} : Finset (Fin v)) = {x, y} :=
        Finset.eq_of_subset_of_card_le hac_sub (by rw [Finset.card_pair hac, Finset.card_pair hxy])
      have hxC : x ∈ C := by
        have hxac : x ∈ ({a, c} : Finset (Fin v)) := hac_eq ▸ Finset.mem_insert_self x {y}
        rcases Finset.mem_insert.mp hxac with rfl | hx'
        · exact haC
        · exact Finset.mem_singleton.mp hx' ▸ hcC
      have hyC : y ∈ C := by
        have hyac : y ∈ ({a, c} : Finset (Fin v)) :=
          hac_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        rcases Finset.mem_insert.mp hyac with rfl | hy'
        · exact haC
        · exact Finset.mem_singleton.mp hy' ▸ hcC
      have hQstar : Q ∈ pairStar (Finset.univ : Finset (Fin v)) (v - 1) x y :=
        mem_pairStar_iff.mpr ⟨hℓ Q hQ, C, hC, hxC, hyC⟩
      rwa [hstar] at hQstar
    have hℱ_eq : ℱ = {P₀} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hP₀)
    rw [hℱ_eq, Finset.card_singleton]
    exact ⟨le_rfl, ⟨fun _ ↦ ⟨x, y, hxy, hstar.symm⟩, fun _ ↦ rfl⟩⟩

/-- Unconditional upper-bound base case `ℓ = v - 1` for every `v : ℕ`. -/
theorem czabarkaConjectureAt_sub_one (v : ℕ) : CzabarkaConjectureAt v (v - 1) := by
  rcases lt_or_ge v 3 with hv | hv
  · match v with
    | 0 => exact czabarkaConjectureAt_self 0
    | 1 =>
      intro ℱ _ hI
      have hemp : ℱ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
        obtain ⟨x, y, hxy, -⟩ := hI P hP P hP
        exact hxy (Subsingleton.elim x y)
      simp [hemp]
    | 2 =>
      intro ℱ hℓ _
      have hsub : ℱ ⊆ Finset.univ.filter (fun P ↦ #P.parts = 1) :=
        fun P hP ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ P, hℓ P hP⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [card_filter_card_parts_eq]
      decide
  · exact (sharpCzabarkaConjectureAt_sub_one hv).czabarkaConjectureAt

/-- Assuming `CzabarkaConjecture`, `CzabarkaConjectureAt v ℓ` holds for all `v, ℓ : ℕ` satisfying
`v + 1 ≤ 2 * ℓ`, including the boundary values `v ≤ ℓ + 1`. -/
theorem CzabarkaConjecture.czabarkaConjectureAt_of_le_two_mul (h : CzabarkaConjecture)
    {v ℓ : ℕ} (hvℓ : v + 1 ≤ 2 * ℓ) : CzabarkaConjectureAt v ℓ := by
  rcases le_or_gt (ℓ + 2) v with hge | hlt
  · exact h v ℓ hge hvℓ
  · rcases lt_trichotomy v ℓ with hv_lt | rfl | hℓ_lt
    · exact czabarkaConjectureAt_of_lt hv_lt
    · exact czabarkaConjectureAt_self v
    · obtain rfl : ℓ = v - 1 := by omega
      exact czabarkaConjectureAt_sub_one v

end BaseCases

section SharpnessWitnesses

private def mkTwoPartFinFour (B C : Finset (Fin 4))
    (h1 : ({B, C} : Finset (Finset (Fin 4))).SupIndep id := by decide)
    (h2 : ({B, C} : Finset (Finset (Fin 4))).sup id = Finset.univ := by decide)
    (h3 : ⊥ ∉ ({B, C} : Finset (Finset (Fin 4))) := by decide) :
    Finpartition (Finset.univ : Finset (Fin 4)) :=
  ⟨{B, C}, h1, h2, h3⟩

/-- Endpoint counterexample at `v = 4, ℓ = 2` (`v = 2 * ℓ`): `(4 - 1).stirlingSecond 2 = 3`,
whereas the four `(3, 1)`-partitions of `Fin 4` together with `{{0, 1}, {2, 3}}` form a
`5`-element `2`-block pair-intersecting family, witnessing sharpness of `v + 1 ≤ 2 * ℓ`. -/
theorem not_czabarkaConjectureAt_four_two : ¬ CzabarkaConjectureAt 4 2 := by
  intro hCz
  let P0 := mkTwoPartFinFour {1, 2, 3} {0}
  let P1 := mkTwoPartFinFour {0, 2, 3} {1}
  let P2 := mkTwoPartFinFour {0, 1, 3} {2}
  let P3 := mkTwoPartFinFour {0, 1, 2} {3}
  let P4 := mkTwoPartFinFour {0, 1} {2, 3}
  let ℱ : Finset (Finpartition (Finset.univ : Finset (Fin 4))) := {P0, P1, P2, P3, P4}
  have hℓ : ∀ P ∈ ℱ, #P.parts = 2 := by
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton]
    rintro P (rfl | rfl | rfl | rfl | rfl) <;> decide
  have hI : IsPairIntersecting ℱ := by
    intro P hP Q hQ
    rw [sharesPair_iff_bot_lt_inf, bot_lt_iff_ne_bot]
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hP hQ
    rcases hP with rfl | rfl | rfl | rfl | rfl <;>
      rcases hQ with rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hcard : #ℱ = 5 := by decide
  have hbound : #ℱ ≤ (4 - 1).stirlingSecond 2 := hCz ℱ hℓ hI
  have hstirl : (4 - 1).stirlingSecond 2 = 3 := by rfl
  omega

/-- `SharpCzabarkaConjectureAt 4 2` fails at the boundary `v = 4, ℓ = 2`. -/
theorem not_sharpCzabarkaConjectureAt_four_two : ¬ SharpCzabarkaConjectureAt 4 2 :=
  fun h ↦ not_czabarkaConjectureAt_four_two h.czabarkaConjectureAt

private theorem stirlingSecond_pos_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < n.stirlingSecond k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [Nat.stirlingSecond_self]
      exact Nat.one_pos
    · rw [Nat.stirlingSecond_succ_left n k (by omega)]
      have hpos : 0 < n.stirlingSecond k := ih hk (Nat.lt_succ_iff.mp hlt)
      exact Nat.add_pos_left (Nat.mul_pos hk hpos) _

/-- Super-quadratic failure regime (`2 ≤ ℓ` and `ℓ ^ 2 < v`): every two `ℓ`-block partitions of
`Fin v` have meet of at most `ℓ ^ 2 < v` blocks and therefore share a pair, so the full `ℓ`-block
layer of cardinality `v.stirlingSecond ℓ > (v - 1).stirlingSecond ℓ` is pair-intersecting. -/
theorem not_czabarkaConjectureAt_of_sq_lt {v ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hv : ℓ ^ 2 < v) :
    ¬ CzabarkaConjectureAt v ℓ := by
  intro hCz
  have hℓv : ℓ < v := by nlinarith
  let ℱ : Finset (Finpartition (Finset.univ : Finset (Fin v))) :=
    Finset.univ.filter fun P ↦ #P.parts = ℓ
  have hℱ_parts : ∀ P ∈ ℱ, #P.parts = ℓ := fun _ hP ↦ (Finset.mem_filter.mp hP).2
  have hℱ_inter : IsPairIntersecting ℱ := by
    intro P hP Q hQ
    rw [sharesPair_iff_bot_lt_inf, bot_lt_iff_ne_bot]
    intro hbot
    have hinf_le : #(P ⊓ Q).parts ≤ ℓ ^ 2 := by
      calc
        #(P ⊓ Q).parts ≤ #P.parts * #Q.parts := card_parts_inf_le_mul P Q
        _ = ℓ ^ 2 := by rw [hℱ_parts P hP, hℱ_parts Q hQ, sq]
    have hinf_eq : #(P ⊓ Q).parts = v := by
      rw [hbot, card_bot, Finset.card_univ, Fintype.card_fin]
    omega
  have hbound : #ℱ ≤ (v - 1).stirlingSecond ℓ := hCz ℱ hℱ_parts hℱ_inter
  have hcard : #ℱ = v.stirlingSecond ℓ := by
    simpa [ℱ] using card_filter_card_parts_eq (Finset.univ : Finset (Fin v)) ℓ
  have hv_eq : v = (v - 1) + 1 := by omega
  have hrec : v.stirlingSecond ℓ =
      ℓ * (v - 1).stirlingSecond ℓ + (v - 1).stirlingSecond (ℓ - 1) := by
    conv_lhs => rw [hv_eq]
    exact Nat.stirlingSecond_succ_left (v - 1) ℓ (by omega)
  have hpos : 0 < (v - 1).stirlingSecond ℓ :=
    stirlingSecond_pos_of_le (by omega) (by omega)
  have hgt : (v - 1).stirlingSecond ℓ < v.stirlingSecond ℓ := by
    have hmul : 2 * (v - 1).stirlingSecond ℓ ≤ ℓ * (v - 1).stirlingSecond ℓ :=
      Nat.mul_le_mul_right _ hℓ
    omega
  omega

end SharpnessWitnesses

end PaperLib.Finpartition
