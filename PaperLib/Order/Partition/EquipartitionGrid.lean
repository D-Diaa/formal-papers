/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Partition.Equipartition

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Exact Set Equipartitions and Subset-Aligned Rectangular Grids

This module develops exact `k`-equipartitions `Set.IsEquipartition` on arbitrary sets `S : Set α`,
their bridge to Mathlib's `Finpartition.IsEquipartition`, and rectangular and subset-aligned grid
equipartitions induced by bijections `S ≃ Fin c₁ × Fin c₂`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Set.IsEquipartition`: exact `k`-equipartition of `S : Set α` into `k` pairwise disjoint blocks
  of equal cardinality `m`.
- `Set.IsEquipartition.toFinpartition`: bridge from an exact `k`-equipartition with positive block
  size on a finite set `S` to `Finpartition hS.toFinset`.
- `Set.gridRows`, `Set.gridCols`: row and column blocks of a rectangular grid on `S` induced by
  `e : S ≃ Fin c₁ × Fin c₂`.

## Main results

- `Set.isEquipartition_def`, `Set.IsEquipartition.subset`, `Set.IsEquipartition.nonempty_of_pos`,
  `Set.IsEquipartition.exists_block_ncard`, `Set.IsEquipartition.ncard_eq_mul`: basic API and the
  multiplicative cardinality identity `S.ncard = k * m` for finite sets.
- `Set.IsEquipartition.mem_toFinpartition_parts`,
  `Set.IsEquipartition.card_mem_toFinpartition_parts`,
  `Set.IsEquipartition.finpartition_isEquipartition`: parts characterization and
  `Finpartition.IsEquipartition` bridge.
- `Set.gridRows_def`, `Set.gridCols_def`, `Set.mem_gridRows_iff`, `Set.mem_gridCols_iff`,
  `Set.gridRows_subset`, `Set.gridCols_subset`, `Set.gridRows_inter_gridCols`,
  `Set.ncard_gridRows_inter_gridCols`, `Set.isEquipartition_gridRows`,
  `Set.isEquipartition_gridCols`: row and column equipartitions and singleton intersections.
- `Set.exists_grid_equiv`, `Set.exists_aligned_grid_equiv`,
  `Set.gridRows_inter_nonempty_of_aligned`, `Set.gridCols_inter_nonempty_iff_of_aligned`:
  existence of rectangular grid coordinates and subset-aligned grid coordinates placing `W ⊆ Y`
  of cardinality `c₃ * c₇` into the first `c₇` columns of a `c₃ × c₄` grid.

## References

- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, `ISBN 978-1-107-60262-5`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`,
  `MR1902334`.

## Tags

set partition, equipartition, Finpartition, rectangular grid
-/

public section

open scoped Function

namespace Set

section Equipartition

variable {α : Type*}

/-- An exact `k`-equipartition of `S : Set α` with block size `m` is an indexed family
`P : Fin k → Set α` of pairwise disjoint subsets whose union is `S` and each of which has
cardinality `m`. -/
structure IsEquipartition (S : Set α) (k m : ℕ) (P : Fin k → Set α) : Prop where
  /-- Distinct blocks `P i` and `P j` are disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on P)
  /-- The union of the blocks `P i` equals `S`. -/
  iUnion_eq : (⋃ i : Fin k, P i) = S
  /-- Every block `P i` has cardinality `m`. -/
  ncard_eq : ∀ i : Fin k, (P i).ncard = m

/-- Definitional unfolding of `Set.IsEquipartition`. -/
theorem isEquipartition_def (S : Set α) (k m : ℕ) (P : Fin k → Set α) :
    S.IsEquipartition k m P ↔
      Pairwise (Disjoint on P) ∧ (⋃ i : Fin k, P i) = S ∧ ∀ i : Fin k, (P i).ncard = m :=
  ⟨fun h ↦ ⟨h.pairwise_disjoint, h.iUnion_eq, h.ncard_eq⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsEquipartition

/-- Every block `P i` of an equipartition of `S` is a subset of `S`. -/
theorem subset {S : Set α} {k m : ℕ} {P : Fin k → Set α}
    (hP : S.IsEquipartition k m P) (i : Fin k) : P i ⊆ S :=
  hP.iUnion_eq ▸ subset_iUnion P i

/-- When the common block cardinality `m` is positive, every block `P i` is nonempty. -/
theorem nonempty_of_pos {S : Set α} {k m : ℕ} {P : Fin k → Set α}
    (hP : S.IsEquipartition k m P) (hm : 0 < m) (i : Fin k) : (P i).Nonempty :=
  nonempty_of_ncard_ne_zero ((hP.ncard_eq i).symm ▸ hm.ne')

/-- There exists a common block cardinality `m'` shared by all blocks `P i`. -/
theorem exists_block_ncard {S : Set α} {k m : ℕ} {P : Fin k → Set α}
    (hP : S.IsEquipartition k m P) : ∃ m' : ℕ, ∀ i : Fin k, (P i).ncard = m' :=
  ⟨m, hP.ncard_eq⟩

/-- When `S` is finite, an exact `k`-equipartition with block size `m` forces `S.ncard = k * m`. -/
theorem ncard_eq_mul {S : Set α} {k m : ℕ} {P : Fin k → Set α}
    (hP : S.IsEquipartition k m P) (hS : S.Finite) : S.ncard = k * m := by
  have hfin : ∀ i : Fin k, (P i).Finite := fun i ↦ hS.subset (hP.subset i)
  rw [← hP.iUnion_eq, ncard_iUnion_of_finite hfin hP.pairwise_disjoint,
    finsum_eq_sum_of_fintype]
  simp [hP.ncard_eq]

/-- Bridge from an exact `k`-equipartition of a finite set `S` with positive block size `m`
to Mathlib's `Finpartition hS.toFinset`. -/
noncomputable def toFinpartition [DecidableEq α] {S : Set α} {k m : ℕ} {P : Fin k → Set α}
    (hP : S.IsEquipartition k m P) (hS : S.Finite) (hm : 0 < m) :
    Finpartition hS.toFinset where
  parts := Finset.univ.image fun i : Fin k ↦ (hS.subset (hP.subset i)).toFinset
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    have hij : i ≠ j := by
      rintro rfl
      exact hAB rfl
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro x hxi hxj
    rw [Finite.mem_toFinset] at hxi hxj
    exact (disjoint_left.mp (hP.pairwise_disjoint hij)) hxi hxj
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and, id_eq, Finite.mem_toFinset, ← hP.iUnion_eq, mem_iUnion]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hne : (hS.subset (hP.subset i)).toFinset.Nonempty :=
      (Finite.toFinset_nonempty _).mpr (hP.nonempty_of_pos hm i)
    exact hne.ne_empty hi

/-- Membership in `(hP.toFinpartition hS hm).parts`. -/
@[simp, grind =]
theorem mem_toFinpartition_parts [DecidableEq α] {S : Set α} {k m : ℕ} {P : Fin k → Set α}
    (hP : S.IsEquipartition k m P) (hS : S.Finite) (hm : 0 < m) (A : Finset α) :
    A ∈ (hP.toFinpartition hS hm).parts ↔
      ∃ i : Fin k, (hS.subset (hP.subset i)).toFinset = A := by
  simp [toFinpartition]

/-- Every block of `hP.toFinpartition hS hm` has cardinality `m`. -/
theorem card_mem_toFinpartition_parts [DecidableEq α] {S : Set α} {k m : ℕ} {P : Fin k → Set α}
    (hP : S.IsEquipartition k m P) (hS : S.Finite) (hm : 0 < m)
    {A : Finset α} (hA : A ∈ (hP.toFinpartition hS hm).parts) : A.card = m := by
  rcases (hP.mem_toFinpartition_parts hS hm A).mp hA with ⟨i, rfl⟩
  rw [← ncard_coe_finset, Finite.coe_toFinset, hP.ncard_eq i]

/-- The `Finpartition` associated with an exact `k`-equipartition of a finite set `S` is a
`Finpartition.IsEquipartition`. -/
theorem finpartition_isEquipartition [DecidableEq α] {S : Set α} {k m : ℕ} {P : Fin k → Set α}
    (hP : S.IsEquipartition k m P) (hS : S.Finite) (hm : 0 < m) :
    (hP.toFinpartition hS hm).IsEquipartition := by
  intro A B hA hB
  rw [hP.card_mem_toFinpartition_parts hS hm hA, hP.card_mem_toFinpartition_parts hS hm hB]
  exact Nat.le_succ m

end IsEquipartition

end Equipartition

section GridEquipartition

variable {α : Type*}

/-- The `g`-th row of a rectangular grid on `S : Set α` induced by `e : S ≃ Fin c₁ × Fin c₂`. -/
@[expose] def gridRows {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂) (g : Fin c₁) : Set α :=
  {x : α | ∃ hx : x ∈ S, (e ⟨x, hx⟩).1 = g}

/-- The `h`-th column of a rectangular grid on `S : Set α` induced by `e : S ≃ Fin c₁ × Fin c₂`. -/
@[expose] def gridCols {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂) (h : Fin c₂) : Set α :=
  {x : α | ∃ hx : x ∈ S, (e ⟨x, hx⟩).2 = h}

/-- Definitional unfolding of `Set.gridRows`. -/
theorem gridRows_def {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂) (g : Fin c₁) :
    gridRows e g = {x : α | ∃ hx : x ∈ S, (e ⟨x, hx⟩).1 = g} := rfl

/-- Definitional unfolding of `Set.gridCols`. -/
theorem gridCols_def {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂) (h : Fin c₂) :
    gridCols e h = {x : α | ∃ hx : x ∈ S, (e ⟨x, hx⟩).2 = h} := rfl

/-- Membership characterization for `Set.gridRows`. -/
@[simp, grind =]
theorem mem_gridRows_iff {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂)
    (g : Fin c₁) (x : α) :
    x ∈ gridRows e g ↔ ∃ hx : x ∈ S, (e ⟨x, hx⟩).1 = g := Iff.rfl

/-- Membership characterization for `Set.gridCols`. -/
@[simp, grind =]
theorem mem_gridCols_iff {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂)
    (h : Fin c₂) (x : α) :
    x ∈ gridCols e h ↔ ∃ hx : x ∈ S, (e ⟨x, hx⟩).2 = h := Iff.rfl

/-- Every row `gridRows e g` is a subset of `S`. -/
theorem gridRows_subset {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂) (g : Fin c₁) :
    gridRows e g ⊆ S := fun _ ⟨hx, _⟩ ↦ hx

/-- Every column `gridCols e h` is a subset of `S`. -/
theorem gridCols_subset {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂) (h : Fin c₂) :
    gridCols e h ⊆ S := fun _ ⟨hx, _⟩ ↦ hx

/-- Each row `gridRows e g` and column `gridCols e h` intersect in the unique singleton
`{(e.symm (g, h)).1}`. -/
theorem gridRows_inter_gridCols {S : Set α} {c₁ c₂ : ℕ}
    (e : S ≃ Fin c₁ × Fin c₂) (g : Fin c₁) (h : Fin c₂) :
    gridRows e g ∩ gridCols e h = {(e.symm (g, h)).1} := by
  ext x
  simp only [mem_inter_iff, mem_gridRows_iff, mem_gridCols_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, hg⟩, ⟨_, hh⟩⟩
    have heq : e ⟨x, hx⟩ = (g, h) := Prod.ext hg hh
    exact congrArg Subtype.val (e.eq_symm_apply.mpr heq)
  · rintro rfl
    refine ⟨⟨(e.symm (g, h)).2, ?_⟩, ⟨(e.symm (g, h)).2, ?_⟩⟩ <;> simp

/-- The intersection of any row and any column of a rectangular grid has cardinality `1`. -/
theorem ncard_gridRows_inter_gridCols {S : Set α} {c₁ c₂ : ℕ}
    (e : S ≃ Fin c₁ × Fin c₂) (g : Fin c₁) (h : Fin c₂) :
    (gridRows e g ∩ gridCols e h).ncard = 1 := by
  rw [gridRows_inter_gridCols, ncard_singleton]

private lemma ncard_gridRows_eq {S : Set α} {c₁ c₂ : ℕ}
    (e : S ≃ Fin c₁ × Fin c₂) (g : Fin c₁) :
    (gridRows e g).ncard = c₂ := by
  have hbij : BijOn (fun h : Fin c₂ ↦ (e.symm (g, h)).1) univ (gridRows e g) := by
    refine ⟨fun h _ ↦ ?_, fun h₁ _ h₂ _ heq ↦ ?_, fun x ⟨hx, hg⟩ ↦ ?_⟩
    · exact ⟨(e.symm (g, h)).2, by simp⟩
    · have hsub : e.symm (g, h₁) = e.symm (g, h₂) := Subtype.ext heq
      have hprod : (g, h₁) = (g, h₂) := e.symm.injective hsub
      exact (Prod.mk.inj hprod).2
    · refine ⟨(e ⟨x, hx⟩).2, mem_univ _, ?_⟩
      dsimp only
      have heq : (g, (e ⟨x, hx⟩).2) = e ⟨x, hx⟩ := Prod.ext hg.symm rfl
      rw [heq, e.symm_apply_apply]
  rw [← hbij.ncard_eq, ncard_univ, Nat.card_fin]

private lemma ncard_gridCols_eq {S : Set α} {c₁ c₂ : ℕ}
    (e : S ≃ Fin c₁ × Fin c₂) (h : Fin c₂) :
    (gridCols e h).ncard = c₁ := by
  have hbij : BijOn (fun g : Fin c₁ ↦ (e.symm (g, h)).1) univ (gridCols e h) := by
    refine ⟨fun g _ ↦ ?_, fun g₁ _ g₂ _ heq ↦ ?_, fun x ⟨hx, hh⟩ ↦ ?_⟩
    · exact ⟨(e.symm (g, h)).2, by simp⟩
    · have hsub : e.symm (g₁, h) = e.symm (g₂, h) := Subtype.ext heq
      have hprod : (g₁, h) = (g₂, h) := e.symm.injective hsub
      exact (Prod.mk.inj hprod).1
    · refine ⟨(e ⟨x, hx⟩).1, mem_univ _, ?_⟩
      dsimp only
      have heq : ((e ⟨x, hx⟩).1, h) = e ⟨x, hx⟩ := Prod.ext rfl hh.symm
      rw [heq, e.symm_apply_apply]
  rw [← hbij.ncard_eq, ncard_univ, Nat.card_fin]

/-- The row family `gridRows e` forms an exact `c₁`-equipartition of `S` with block size `c₂`. -/
theorem isEquipartition_gridRows {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂) :
    S.IsEquipartition c₁ c₂ (gridRows e) where
  pairwise_disjoint := by
    intro g₁ g₂ hne
    rw [Function.onFun, disjoint_left]
    rintro x ⟨hx, hg₁⟩ ⟨_, hg₂⟩
    exact hne (hg₁.symm.trans hg₂)
  iUnion_eq := by
    ext x
    simp only [mem_iUnion, mem_gridRows_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨(e ⟨x, hx⟩).1, hx, rfl⟩⟩
  ncard_eq := ncard_gridRows_eq e

/-- The column family `gridCols e` forms an exact `c₂`-equipartition of `S` with block size `c₁`. -/
theorem isEquipartition_gridCols {S : Set α} {c₁ c₂ : ℕ} (e : S ≃ Fin c₁ × Fin c₂) :
    S.IsEquipartition c₂ c₁ (gridCols e) where
  pairwise_disjoint := by
    intro h₁ h₂ hne
    rw [Function.onFun, disjoint_left]
    rintro x ⟨hx, hh₁⟩ ⟨_, hh₂⟩
    exact hne (hh₁.symm.trans hh₂)
  iUnion_eq := by
    ext x
    simp only [mem_iUnion, mem_gridCols_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨(e ⟨x, hx⟩).2, hx, rfl⟩⟩
  ncard_eq := ncard_gridCols_eq e

/-- Every finite set `S : Set α` of cardinality `c₁ * c₂` admits a bijection
`S ≃ Fin c₁ × Fin c₂`. -/
theorem exists_grid_equiv {S : Set α} (hS : S.Finite) {c₁ c₂ : ℕ} (hcard : S.ncard = c₁ * c₂) :
    Nonempty (S ≃ Fin c₁ × Fin c₂) := by
  have : Finite S := hS.to_subtype
  have hS' : Nat.card S = c₁ * c₂ := by simpa [Nat.card_coe_set_eq] using hcard
  exact ⟨(_root_.Finite.equivFinOfCardEq hS').trans finProdFinEquiv.symm⟩

private lemma exists_aligned_grid_equiv_of_le {Y W : Set α} (hYfin : Y.Finite)
    {c₃ c₄ c₇ : ℕ} (hWY : W ⊆ Y) (hc7 : c₇ ≤ c₄)
    (hY : Y.ncard = c₃ * c₄) (hW : W.ncard = c₃ * c₇) :
    ∃ e : Y ≃ Fin c₃ × Fin c₄, ∀ v : Y, v.1 ∈ W ↔ (e v).2.1 < c₇ := by
  classical
  have hWfin : W.Finite := hYfin.subset hWY
  have hdiff_fin : (Y \ W).Finite := hYfin.sdiff
  have hdiff_card : (Y \ W).ncard = c₃ * (c₄ - c₇) := by
    rw [ncard_sdiff hWY hWfin, hY, hW, Nat.mul_sub]
  obtain ⟨eW⟩ := exists_grid_equiv hWfin hW
  obtain ⟨eD⟩ := exists_grid_equiv hdiff_fin hdiff_card
  let eSum : Y ≃ (Fin c₃ × Fin c₇) ⊕ (Fin c₃ × Fin (c₄ - c₇)) :=
    (Equiv.Set.sumDiffSubset hWY).symm.trans (Equiv.sumCongr eW eD)
  let eCol : Fin c₇ ⊕ Fin (c₄ - c₇) ≃ Fin c₄ :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hc7))
  let e : Y ≃ Fin c₃ × Fin c₄ :=
    eSum.trans ((Equiv.prodSumDistrib (Fin c₃) (Fin c₇) (Fin (c₄ - c₇))).symm.trans
      (Equiv.prodCongrRight fun _ ↦ eCol))
  refine ⟨e, fun v ↦ ?_⟩
  by_cases hv : v.1 ∈ W
  · have hsum : eSum v = Sum.inl (eW ⟨v.1, hv⟩) := by
      simp [eSum, Equiv.Set.sumDiffSubset_symm_apply_of_mem hWY hv]
    have hlt : (e v).2.1 < c₇ := by
      simp [e, eCol, hsum]
    exact iff_of_true hv hlt
  · have hsum : eSum v = Sum.inr (eD ⟨v.1, ⟨v.2, hv⟩⟩) := by
      simp [eSum, Equiv.Set.sumDiffSubset_symm_apply_of_notMem hWY hv]
    have hnlt : ¬ (e v).2.1 < c₇ := by
      simp [e, eCol, hsum]
    exact iff_of_false hv hnlt

/-- Given a finite set `Y : Set α` of cardinality `c₃ * c₄` and a subset `W ⊆ Y` of cardinality
`c₃ * c₇`, there exists a grid bijection `e : Y ≃ Fin c₃ × Fin c₄` such that `W` occupies
precisely the columns with index `< c₇`. -/
theorem exists_aligned_grid_equiv {Y W : Set α} (hYfin : Y.Finite) {c₃ c₄ c₇ : ℕ}
    (hWY : W ⊆ Y) (hY : Y.ncard = c₃ * c₄) (hW : W.ncard = c₃ * c₇) :
    ∃ e : Y ≃ Fin c₃ × Fin c₄, ∀ v : Y, v.1 ∈ W ↔ (e v).2.1 < c₇ := by
  by_cases hc3 : c₃ = 0
  · subst hc3
    simp only [zero_mul, ncard_eq_zero hYfin] at hY
    subst hY
    have hWempty : W = ∅ := eq_empty_of_subset hWY rfl
    subst hWempty
    refine ⟨Equiv.equivOfIsEmpty (∅ : Set α) (Fin 0 × Fin c₄), fun v ↦ ?_⟩
    exact False.elim (notMem_empty v.1 v.2)
  · have hc7 : c₇ ≤ c₄ := by
      have hle : c₃ * c₇ ≤ c₃ * c₄ := by
        rw [← hW, ← hY]
        exact ncard_le_ncard hWY hYfin
      exact Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hc3)
    exact exists_aligned_grid_equiv_of_le hYfin hWY hc7 hY hW

/-- Under an aligned grid bijection `e : Y ≃ Fin c₃ × Fin c₄` placing `W` in columns `< c₇`,
every row `gridRows e g` meets `W` whenever `0 < c₇`. -/
theorem gridRows_inter_nonempty_of_aligned {Y W : Set α} {c₃ c₄ c₇ : ℕ}
    (e : Y ≃ Fin c₃ × Fin c₄) (halign : ∀ v : Y, v.1 ∈ W ↔ (e v).2.1 < c₇)
    (hc7 : 0 < c₇) (hc4 : c₇ ≤ c₄) (g : Fin c₃) :
    (gridRows e g ∩ W).Nonempty := by
  let h : Fin c₄ := ⟨0, lt_of_lt_of_le hc7 hc4⟩
  let v : Y := e.symm (g, h)
  refine ⟨v.1, ⟨v.2, ?_⟩, (halign v).mpr ?_⟩
  · simp [v]
  · simp [v, h, hc7]

/-- Under an aligned grid bijection `e : Y ≃ Fin c₃ × Fin c₄` placing `W` in columns `< c₇`,
column `gridCols e h` meets `W` if and only if `h.1 < c₇` (assuming `0 < c₃`). -/
theorem gridCols_inter_nonempty_iff_of_aligned {Y W : Set α} {c₃ c₄ c₇ : ℕ}
    (e : Y ≃ Fin c₃ × Fin c₄) (halign : ∀ v : Y, v.1 ∈ W ↔ (e v).2.1 < c₇)
    (hc3 : 0 < c₃) (h : Fin c₄) :
    (gridCols e h ∩ W).Nonempty ↔ h.1 < c₇ := by
  constructor
  · rintro ⟨x, ⟨hx, hh⟩, hxW⟩
    have hlt : (e ⟨x, hx⟩).2.1 < c₇ := (halign ⟨x, hx⟩).mp hxW
    rwa [hh] at hlt
  · intro hh
    let g : Fin c₃ := ⟨0, hc3⟩
    let v : Y := e.symm (g, h)
    refine ⟨v.1, ⟨v.2, ?_⟩, (halign v).mpr ?_⟩
    · simp [v]
    · simp [v, hh]

-- Non-vacuity check on `Fin 2 × Fin 3`: rows form a `2`-equipartition of block size `3`,
-- columns form a `3`-equipartition of block size `2`, and row-column intersections are
-- singletons.
example :
    let Y : Set (Fin 2 × Fin 3) := univ
    let e : Y ≃ Fin 2 × Fin 3 := Equiv.Set.univ (Fin 2 × Fin 3)
    Y.IsEquipartition 2 3 (gridRows e) ∧
      Y.IsEquipartition 3 2 (gridCols e) ∧
      ∀ g h, (gridRows e g ∩ gridCols e h).ncard = 1 := by
  intro Y e
  exact ⟨isEquipartition_gridRows e, isEquipartition_gridCols e,
    ncard_gridRows_inter_gridCols e⟩

end GridEquipartition

end Set
