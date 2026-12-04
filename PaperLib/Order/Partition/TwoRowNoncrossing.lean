/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Partition.TwoRowCategory
public import PaperLib.Order.Partition.Noncrossing

import PaperLib.Order.Partition.Mobius

/-!
# Noncrossing Two-Row Set Partitions and Free Partition Categories

Combinatorial foundations of noncrossing two-row set partitions (`NC` and `NC_2`) via the
clockwise boundary representation, proving noncrossingness of fundamental generators, closure under
upside-down turning, horizontal concatenation, and vertical composition, and instantiating
Banica–Speicher's `PaperLib.Finpartition.TwoRow.IsPartitionCategory` (while refuting
`PaperLib.Finpartition.TwoRow.IsClassicalPartitionCategory`). All proofs use only standard Lean
axioms.

## Main declarations

* `PaperLib.Finpartition.TwoRow.boundaryEquiv`, `PaperLib.Finpartition.TwoRow.boundaryPartition`,
  `PaperLib.Finpartition.TwoRow.IsNoncrossing`,
  `PaperLib.Finpartition.TwoRow.isNoncrossing_iff_sameBlock`: clockwise boundary bijection
  `(Fin m ⊕ Fin n) ≃ Fin (m + n)` and noncrossing two-row predicate.
* `PaperLib.Finpartition.TwoRow.isNoncrossing_idPartition`,
  `PaperLib.Finpartition.TwoRow.isNoncrossing_pairCap`,
  `PaperLib.Finpartition.TwoRow.isNoncrossing_pairCup`,
  `PaperLib.Finpartition.TwoRow.not_isNoncrossing_swapPartition`: generator noncrossingness and
  crossing witness `swapPartition`.
* `PaperLib.Finpartition.TwoRow.isNoncrossing_flip`,
  `PaperLib.Finpartition.TwoRow.isNoncrossing_hconcat`,
  `PaperLib.Finpartition.TwoRow.isNoncrossing_vcomp`: closure of `IsNoncrossing` under
  categorical operations.
* `PaperLib.Finpartition.TwoRow.noncrossingPartitions`,
  `PaperLib.Finpartition.TwoRow.noncrossingPairPartitions`,
  `PaperLib.Finpartition.TwoRow.isPartitionCategory_noncrossingPartitions`,
  `PaperLib.Finpartition.TwoRow.isPartitionCategory_noncrossingPairPartitions`,
  `PaperLib.Finpartition.TwoRow.not_isClassicalPartitionCategory_noncrossingPartitions`,
  `PaperLib.Finpartition.TwoRow.not_isClassicalPartitionCategory_noncrossingPairPartitions`,
  `PaperLib.Finpartition.TwoRow.noncrossingPairPartitions_ne_noncrossingPartitions`,
  `PaperLib.Finpartition.TwoRow.noncrossingPartitions_ne_allPartitions`:
  noncrossing partition categories `NC` and `NC_2` and strict separation witnesses.

## References

* T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*, Adv. Math. **222** (2009),
  1461–1501, doi:10.1016/j.aim.2009.06.009.
* A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, LMS Lecture Note
  Series 335, Cambridge University Press, 2006, doi:10.1017/cbo9780511735127.
-/

open Finset Finpartition

namespace PaperLib.Finpartition

public section

namespace TwoRow

section BoundaryNoncrossing

/-- Clockwise boundary bijection `(Fin m ⊕ Fin n) ≃ Fin (m + n)` ordering upper points
left-to-right (`Sum.inl i ↦ i`) followed by lower points right-to-left
(`Sum.inr j ↦ m + (n - 1 - j)`). -/
def boundaryEquiv (m n : ℕ) : (Fin m ⊕ Fin n) ≃ Fin (m + n) where
  toFun
    | Sum.inl i => Fin.castAdd n i
    | Sum.inr j => Fin.natAdd m j.rev
  invFun k :=
    if hk : k.1 < m then Sum.inl ⟨k.1, hk⟩
    else Sum.inr (Fin.rev ⟨k.1 - m, by omega⟩)
  left_inv := by
    rintro (i | j)
    · simp
    · have hnot : ¬ m + (j.rev).1 < m := by omega
      simp only [Fin.natAdd, dite_eq_right hnot]
      have hj : (⟨m + (j.rev).1 - m, by omega⟩ : Fin n) = j.rev := by ext; simp
      rw [hj, Fin.rev_rev]
  right_inv k := by
    by_cases hk : k.1 < m
    · simp only [dite_eq_left hk]; ext; simp
    · simp only [dite_eq_right hk]; ext; simp; omega

/-- Evaluation of `boundaryEquiv m n` on an upper point `Sum.inl i`. -/
@[simp]
theorem boundaryEquiv_inl {m n : ℕ} (i : Fin m) :
    boundaryEquiv m n (Sum.inl i) = Fin.castAdd n i := by
  rfl

/-- Evaluation of `boundaryEquiv m n` on a lower point `Sum.inr j`. -/
@[simp]
theorem boundaryEquiv_inr {m n : ℕ} (j : Fin n) :
    boundaryEquiv m n (Sum.inr j) = Fin.natAdd m j.rev := by
  rfl

private def boundarySetEquiv (m n : ℕ) :
    (univ : Finset (Fin m ⊕ Fin n)) ≃ (univ : Finset (Fin (m + n))) where
  toFun x := ⟨boundaryEquiv m n x.1, mem_univ _⟩
  invFun y := ⟨(boundaryEquiv m n).symm y.1, mem_univ _⟩
  left_inv x := Subtype.ext ((boundaryEquiv m n).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((boundaryEquiv m n).apply_symm_apply y.1)

/-- Transport a two-row partition `π : TwoRow m n` to a partition of `univ : Finset (Fin (m + n))`
along the clockwise boundary bijection `boundaryEquiv m n`. -/
def boundaryPartition {m n : ℕ} (π : TwoRow m n) :
    _root_.Finpartition (univ : Finset (Fin (m + n))) :=
  mapSetEquiv (boundarySetEquiv m n) π

/-- Same-block characterization of `boundaryPartition π` via `(boundaryEquiv m n).symm`. -/
@[grind =]
theorem sameBlock_boundaryPartition_iff {m n : ℕ} (π : TwoRow m n) (a b : Fin (m + n)) :
    (boundaryPartition π).SameBlock a b ↔
      π.SameBlock ((boundaryEquiv m n).symm a) ((boundaryEquiv m n).symm b) := by
  simp only [boundaryPartition, sameBlock_iff, mapSetEquiv_def, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, ha, hb⟩
    rw [mem_mapBlock] at ha hb
    rcases ha with ⟨_, ha⟩
    rcases hb with ⟨_, hb⟩
    exact ⟨B, hB, ha, hb⟩
  · rintro ⟨B, hB, ha, hb⟩
    refine ⟨mapBlock (boundarySetEquiv m n) B, ⟨B, hB, rfl⟩, ?_, ?_⟩
    · exact (mem_mapBlock (boundarySetEquiv m n)).2 ⟨mem_univ _, ha⟩
    · exact (mem_mapBlock (boundarySetEquiv m n)).2 ⟨mem_univ _, hb⟩

/-- Same-block characterization of `boundaryPartition π` evaluated on `boundaryEquiv m n`. -/
theorem sameBlock_boundaryPartition_apply_iff {m n : ℕ} (π : TwoRow m n)
    (u v : Fin m ⊕ Fin n) :
    (boundaryPartition π).SameBlock (boundaryEquiv m n u) (boundaryEquiv m n v) ↔
      π.SameBlock u v := by
  rw [sameBlock_boundaryPartition_iff, (boundaryEquiv m n).symm_apply_apply,
    (boundaryEquiv m n).symm_apply_apply]

/-- A two-row partition `π : TwoRow m n` is *noncrossing* if its transport `boundaryPartition π`
along the clockwise boundary bijection `boundaryEquiv m n` is noncrossing. -/
def IsNoncrossing {m n : ℕ} (π : TwoRow m n) : Prop :=
  (boundaryPartition π).IsNoncrossing

/-- Same-block characterization of `TwoRow.IsNoncrossing` in the clockwise boundary order
`boundaryEquiv m n`. -/
theorem isNoncrossing_iff_sameBlock {m n : ℕ} {π : TwoRow m n} :
    π.IsNoncrossing ↔
      ∀ a b c d : Fin m ⊕ Fin n,
        boundaryEquiv m n a < boundaryEquiv m n b →
        boundaryEquiv m n b < boundaryEquiv m n c →
        boundaryEquiv m n c < boundaryEquiv m n d →
        π.SameBlock a c → π.SameBlock b d → π.SameBlock a b := by
  rw [IsNoncrossing, _root_.Finpartition.isNoncrossing_iff_sameBlock]
  refine ⟨fun h a b c d hab hbc hcd hac hbd ↦ ?_, fun h a _ b _ c _ d _ hab hbc hcd hac hbd ↦ ?_⟩
  · have hres := h (boundaryEquiv m n a) (mem_univ _) (boundaryEquiv m n b) (mem_univ _)
      (boundaryEquiv m n c) (mem_univ _) (boundaryEquiv m n d) (mem_univ _) hab hbc hcd
      ((sameBlock_boundaryPartition_apply_iff π a c).2 hac)
      ((sameBlock_boundaryPartition_apply_iff π b d).2 hbd)
    exact (sameBlock_boundaryPartition_apply_iff π a b).1 hres
  · rw [sameBlock_boundaryPartition_iff] at hac hbd ⊢
    exact h _ _ _ _
      (by simpa only [Equiv.apply_symm_apply] using hab)
      (by simpa only [Equiv.apply_symm_apply] using hbc)
      (by simpa only [Equiv.apply_symm_apply] using hcd)
      hac hbd

/-- The identity partition `idPartition n` is noncrossing for every `n : ℕ`. -/
theorem isNoncrossing_idPartition (n : ℕ) : (idPartition n).IsNoncrossing := by
  rw [isNoncrossing_iff_sameBlock]
  intro a b c d hab hbc hcd hac hbd
  rw [sameBlock_idPartition_iff] at hac hbd ⊢
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, boundaryEquiv_inl, boundaryEquiv_inr,
      Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hab hbc hcd hac hbd ⊢ <;>
    omega

/-- The semicircle cap `pairCap` is noncrossing. -/
theorem isNoncrossing_pairCap : pairCap.IsNoncrossing := by
  rw [isNoncrossing_iff_sameBlock]
  intro a b c d hab hbc hcd
  have ha := (boundaryEquiv 0 2 a).2
  have hd := (boundaryEquiv 0 2 d).2
  have h1 : (boundaryEquiv 0 2 a).1 < (boundaryEquiv 0 2 b).1 := hab
  have h2 : (boundaryEquiv 0 2 b).1 < (boundaryEquiv 0 2 c).1 := hbc
  have h3 : (boundaryEquiv 0 2 c).1 < (boundaryEquiv 0 2 d).1 := hcd
  omega

/-- The semicircle cup `pairCup` is noncrossing. -/
theorem isNoncrossing_pairCup : pairCup.IsNoncrossing := by
  rw [isNoncrossing_iff_sameBlock]
  intro a b c d hab hbc hcd
  have ha := (boundaryEquiv 2 0 a).2
  have hd := (boundaryEquiv 2 0 d).2
  have h1 : (boundaryEquiv 2 0 a).1 < (boundaryEquiv 2 0 b).1 := hab
  have h2 : (boundaryEquiv 2 0 b).1 < (boundaryEquiv 2 0 c).1 := hbc
  have h3 : (boundaryEquiv 2 0 c).1 < (boundaryEquiv 2 0 d).1 := hcd
  omega

/-- The crossing swap partition `swapPartition` is not noncrossing. -/
theorem not_isNoncrossing_swapPartition : ¬ swapPartition.IsNoncrossing := by
  intro hnc
  have h01 : swapPartition.SameBlock (Sum.inl 0) (Sum.inl 1) := by
    refine isNoncrossing_iff_sameBlock.1 hnc (Sum.inl 0) (Sum.inl 1) (Sum.inr 1) (Sum.inr 0)
      ?_ ?_ ?_ ?_ ?_
    · simp only [boundaryEquiv_inl, Fin.lt_def, Fin.val_castAdd]; decide
    · simp only [boundaryEquiv_inl, boundaryEquiv_inr, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev]; decide
    · simp only [boundaryEquiv_inr, Fin.lt_def, Fin.val_natAdd, Fin.val_rev]; decide
    · rw [sameBlock_swapPartition_iff]; decide
    · rw [sameBlock_swapPartition_iff]; decide
  rw [sameBlock_swapPartition_iff] at h01
  revert h01; decide

/-- Upside-down involution `flip` preserves `TwoRow.IsNoncrossing`. -/
theorem isNoncrossing_flip {m n : ℕ} {π : TwoRow m n} (hπ : π.IsNoncrossing) :
    (flip π).IsNoncrossing := by
  have hswap_lt : ∀ u v : Fin n ⊕ Fin m,
      boundaryEquiv n m u < boundaryEquiv n m v ↔
        boundaryEquiv m n v.swap < boundaryEquiv m n u.swap := by
    intro u v
    rcases u with j | i <;> rcases v with j' | i' <;>
      simp only [Sum.swap_inl, Sum.swap_inr, boundaryEquiv_inl, boundaryEquiv_inr,
        Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] <;>
      omega
  rw [isNoncrossing_iff_sameBlock]
  intro a b c d hab hbc hcd hac hbd
  rw [sameBlock_flip_iff] at hac hbd ⊢
  rw [hswap_lt] at hab hbc hcd
  have hdc := isNoncrossing_iff_sameBlock.1 hπ d.swap c.swap b.swap a.swap
    hcd hbc hab hbd.symm hac.symm
  exact hac.trans (hdc.symm.trans hbd.symm)

/-- Horizontal concatenation `hconcat` preserves `TwoRow.IsNoncrossing`. -/
theorem isNoncrossing_hconcat {m₁ n₁ m₂ n₂ : ℕ} {π : TwoRow m₁ n₁} {σ : TwoRow m₂ n₂}
    (hπ : π.IsNoncrossing) (hσ : σ.IsNoncrossing) : (hconcat π σ).IsNoncrossing := by
  have hL_lt : ∀ u v : Fin m₁ ⊕ Fin n₁,
      boundaryEquiv (m₁ + m₂) (n₁ + n₂) (hconcatEmbL m₁ n₁ m₂ n₂ u) <
        boundaryEquiv (m₁ + m₂) (n₁ + n₂) (hconcatEmbL m₁ n₁ m₂ n₂ v) ↔
          boundaryEquiv m₁ n₁ u < boundaryEquiv m₁ n₁ v := fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [hconcatEmbL_inl, hconcatEmbL_inr, boundaryEquiv_inl, boundaryEquiv_inr,
        Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] <;> omega
  have hR_lt : ∀ u v : Fin m₂ ⊕ Fin n₂,
      boundaryEquiv (m₁ + m₂) (n₁ + n₂) (hconcatEmbR m₁ n₁ m₂ n₂ u) <
        boundaryEquiv (m₁ + m₂) (n₁ + n₂) (hconcatEmbR m₁ n₁ m₂ n₂ v) ↔
          boundaryEquiv m₂ n₂ u < boundaryEquiv m₂ n₂ v := fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [hconcatEmbR_inl, hconcatEmbR_inr, boundaryEquiv_inl, boundaryEquiv_inr,
        Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] <;> omega
  have hL_rng : ∀ u : Fin m₁ ⊕ Fin n₁,
      (boundaryEquiv (m₁ + m₂) (n₁ + n₂) (hconcatEmbL m₁ n₁ m₂ n₂ u)).1 < m₁ ∨
        m₁ + m₂ + n₂ ≤ (boundaryEquiv (m₁ + m₂) (n₁ + n₂) (hconcatEmbL m₁ n₁ m₂ n₂ u)).1 :=
    fun u ↦ by
      rcases u with i | j <;>
        simp only [hconcatEmbL_inl, hconcatEmbL_inr, boundaryEquiv_inl, boundaryEquiv_inr,
          Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] <;> omega
  have hR_rng : ∀ u : Fin m₂ ⊕ Fin n₂,
      m₁ ≤ (boundaryEquiv (m₁ + m₂) (n₁ + n₂) (hconcatEmbR m₁ n₁ m₂ n₂ u)).1 ∧
        (boundaryEquiv (m₁ + m₂) (n₁ + n₂) (hconcatEmbR m₁ n₁ m₂ n₂ u)).1 < m₁ + m₂ + n₂ :=
    fun u ↦ by
      rcases u with i | j <;>
        simp only [hconcatEmbR_inl, hconcatEmbR_inr, boundaryEquiv_inl, boundaryEquiv_inr,
          Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] <;> omega
  rw [isNoncrossing_iff_sameBlock]
  intro a b c d hab hbc hcd hac hbd
  rw [sameBlock_hconcat_iff] at hac hbd ⊢
  rcases hac with ⟨ua, uc, rfl, rfl, huac⟩ | ⟨ua, uc, rfl, rfl, huac⟩ <;>
    rcases hbd with ⟨ub, ud, rfl, rfl, hubd⟩ | ⟨ub, ud, rfl, rfl, hubd⟩
  · exact Or.inl ⟨ua, ub, rfl, rfl, isNoncrossing_iff_sameBlock.1 hπ ua ub uc ud
      ((hL_lt ua ub).1 hab) ((hL_lt ub uc).1 hbc) ((hL_lt uc ud).1 hcd) huac hubd⟩
  · have h1 := hL_rng ua; have h2 := hR_rng ub; have h3 := hL_rng uc; have h4 := hR_rng ud
    have h_ab : (boundaryEquiv _ _ (hconcatEmbL m₁ n₁ m₂ n₂ ua)).1 <
        (boundaryEquiv _ _ (hconcatEmbR m₁ n₁ m₂ n₂ ub)).1 := hab
    have h_bc : (boundaryEquiv _ _ (hconcatEmbR m₁ n₁ m₂ n₂ ub)).1 <
        (boundaryEquiv _ _ (hconcatEmbL m₁ n₁ m₂ n₂ uc)).1 := hbc
    have h_cd : (boundaryEquiv _ _ (hconcatEmbL m₁ n₁ m₂ n₂ uc)).1 <
        (boundaryEquiv _ _ (hconcatEmbR m₁ n₁ m₂ n₂ ud)).1 := hcd
    omega
  · have h1 := hR_rng ua; have h2 := hL_rng ub; have h3 := hR_rng uc
    have h_ab : (boundaryEquiv _ _ (hconcatEmbR m₁ n₁ m₂ n₂ ua)).1 <
        (boundaryEquiv _ _ (hconcatEmbL m₁ n₁ m₂ n₂ ub)).1 := hab
    have h_bc : (boundaryEquiv _ _ (hconcatEmbL m₁ n₁ m₂ n₂ ub)).1 <
        (boundaryEquiv _ _ (hconcatEmbR m₁ n₁ m₂ n₂ uc)).1 := hbc
    omega
  · exact Or.inr ⟨ua, ub, rfl, rfl, isNoncrossing_iff_sameBlock.1 hσ ua ub uc ud
      ((hR_lt ua ub).1 hab) ((hR_lt ub uc).1 hbc) ((hR_lt uc ud).1 hcd) huac hubd⟩

private noncomputable def restrictPartition {α : Type*} [DecidableEq α] {S S' : Finset α}
    (hS' : S' ⊆ S) (P : _root_.Finpartition S) : _root_.Finpartition S' :=
  ofSubtypeSetoid S' (P.toSetoid.comap fun x : ↥S' ↦ ⟨x.1, hS' x.2⟩)

private lemma sameBlock_restrictPartition_iff {α : Type*} [DecidableEq α] {S S' : Finset α}
    (hS' : S' ⊆ S) (P : _root_.Finpartition S) {a b : α} (ha : a ∈ S') (hb : b ∈ S') :
    (restrictPartition hS' P).SameBlock a b ↔ P.SameBlock a b := by
  rw [restrictPartition,
    sameBlock_ofSubtypeSetoid_iff (s := S')
      (r := P.toSetoid.comap fun x : ↥S' ↦ ⟨x.1, hS' x.2⟩)
      (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)]
  exact toSetoid_r_iff _ _ _

private lemma isNoncrossing_restrictSet {α : Type*} [LinearOrder α] {S S' : Finset α}
    (hS' : S' ⊆ S) {P : _root_.Finpartition S} (hP : P.IsNoncrossing) :
    (restrictPartition hS' P).IsNoncrossing := by
  rw [_root_.Finpartition.isNoncrossing_iff_sameBlock]
  intro a ha b hb c hc d hd hab hbc hcd hac hbd
  rw [sameBlock_restrictPartition_iff hS' P ha hc] at hac
  rw [sameBlock_restrictPartition_iff hS' P hb hd] at hbd
  rw [sameBlock_restrictPartition_iff hS' P ha hb]
  exact _root_.Finpartition.isNoncrossing_iff_sameBlock.1 hP a (hS' ha) b (hS' hb) c (hS' hc)
    d (hS' hd) hab hbc hcd hac hbd

private lemma adj_cross_left {α : Type*} [LinearOrder α] {S : Finset α}
    {P : _root_.Finpartition S} (hP : P.IsNoncrossing)
    {a b c d z₁ z₂ : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hbd : P.SameBlock b d) (haz₁ : P.SameBlock a z₁) (hcz₂ : P.SameBlock c z₂)
    (hnb1 : ¬ P.SameBlock b z₁) (hnb2 : ¬ P.SameBlock b z₂) (hnab : ¬ P.SameBlock a b)
    (hl : ∀ w ∈ S, w ≠ z₁ → w ≠ z₂ → (w < z₁ ↔ w < z₂))
    (hr : ∀ w ∈ S, w ≠ z₁ → w ≠ z₂ → (z₁ < w ↔ z₂ < w)) : False := by
  have hb1 : b ≠ z₁ := fun h ↦ hnb1 (h ▸ P.sameBlock_refl hb)
  have hb2 : b ≠ z₂ := fun h ↦ hnb2 (h ▸ P.sameBlock_refl hb)
  have hd1 : d ≠ z₁ := fun h ↦ hnb1 (hbd.trans (h ▸ P.sameBlock_refl hd))
  have hd2 : d ≠ z₂ := fun h ↦ hnb2 (hbd.trans (h ▸ P.sameBlock_refl hd))
  rcases lt_trichotomy z₁ b with hz1b | rfl | hbz1
  · exact hnb2 (_root_.Finpartition.isNoncrossing_iff_sameBlock.1 hP z₂ hz₂ b hb c hc d hd
      ((hr b hb hb1 hb2).1 hz1b) hbc hcd hcz₂.symm hbd).symm
  · exact (hb1 rfl).elim
  · rcases lt_trichotomy z₁ d with hz1d | rfl | hdz1
    · exact hnab (_root_.Finpartition.isNoncrossing_iff_sameBlock.1 hP a ha b hb z₁ hz₁ d hd
        hab hbz1 hz1d haz₁ hbd)
    · exact (hd1 rfl).elim
    · exact hnb2 ((_root_.Finpartition.isNoncrossing_iff_sameBlock.1 hP b hb c hc d hd z₂ hz₂
        hbc hcd ((hl d hd hd1 hd2).1 hdz1) hbd hcz₂).trans hcz₂)

private lemma adj_cross_right {α : Type*} [LinearOrder α] {S : Finset α}
    {P : _root_.Finpartition S} (hP : P.IsNoncrossing)
    {a b c d z₁ z₂ : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : P.SameBlock a c) (hbz₁ : P.SameBlock b z₁) (hdz₂ : P.SameBlock d z₂)
    (hna1 : ¬ P.SameBlock a z₁) (hna2 : ¬ P.SameBlock a z₂) (hnab : ¬ P.SameBlock a b)
    (hl : ∀ w ∈ S, w ≠ z₁ → w ≠ z₂ → (w < z₁ ↔ w < z₂))
    (hr : ∀ w ∈ S, w ≠ z₁ → w ≠ z₂ → (z₁ < w ↔ z₂ < w)) : False := by
  have ha1 : a ≠ z₁ := fun h ↦ hna1 (h ▸ P.sameBlock_refl ha)
  have ha2 : a ≠ z₂ := fun h ↦ hna2 (h ▸ P.sameBlock_refl ha)
  have hc1 : c ≠ z₁ := fun h ↦ hna1 (hac.trans (h ▸ P.sameBlock_refl hc))
  have hc2 : c ≠ z₂ := fun h ↦ hna2 (hac.trans (h ▸ P.sameBlock_refl hc))
  rcases lt_trichotomy z₁ a with hz1a | rfl | haz1
  · exact hna1 (_root_.Finpartition.isNoncrossing_iff_sameBlock.1 hP z₁ hz₁ a ha b hb c hc
      hz1a hab hbc hbz₁.symm hac).symm
  · exact (ha1 rfl).elim
  · rcases lt_trichotomy z₁ c with hz1c | rfl | hcz1
    · exact hna2 (_root_.Finpartition.isNoncrossing_iff_sameBlock.1 hP a ha z₂ hz₂ c hc d hd
        ((hl a ha ha1 ha2).1 haz1) ((hr c hc hc1 hc2).1 hz1c) hcd hac hdz₂.symm)
    · exact (hc1 rfl).elim
    · exact hnab (_root_.Finpartition.isNoncrossing_iff_sameBlock.1 hP a ha b hb c hc z₁ hz₁
        hab hbc hcz1 hac hbz₁)

private lemma isNoncrossing_sup_pairPartition_of_adj {α : Type*} [LinearOrder α]
    {S : Finset α} {P : _root_.Finpartition S} (hP : P.IsNoncrossing)
    {x y : α} (hxy : {x, y} ⊆ S) (hx_lt_y : x < y)
    (hadj : ∀ z ∈ S, ¬ (x < z ∧ z < y)) :
    (P ⊔ pairPartition S x y hxy).IsNoncrossing := by
  have hx : x ∈ S := hxy (mem_insert_self x {y})
  have hy : y ∈ S := hxy (mem_insert_of_mem (mem_singleton_self y))
  have hl : ∀ w ∈ S, w ≠ x → w ≠ y → (w < x ↔ w < y) := fun w hw hwx hwy ↦
    ⟨fun h ↦ h.trans hx_lt_y, fun h ↦ by_contra fun hle ↦
      hadj w hw ⟨lt_of_le_of_ne (not_lt.1 hle) hwx.symm, h⟩⟩
  have hr : ∀ w ∈ S, w ≠ x → w ≠ y → (x < w ↔ y < w) := fun w hw hwx hwy ↦
    ⟨fun h ↦ by_contra fun hle ↦
      hadj w hw ⟨h, lt_of_le_of_ne (not_lt.1 hle) hwy⟩, fun h ↦ hx_lt_y.trans h⟩
  rw [_root_.Finpartition.isNoncrossing_iff_sameBlock]
  intro a ha b hb c hc d hd hab hbc hcd hac hbd
  rw [sameBlock_sup_pairPartition_iff] at hac hbd ⊢
  by_contra hnot
  have hnab : ¬ P.SameBlock a b := fun h ↦ hnot (Or.inl h)
  have hnxy : ¬ (P.SameBlock a x ∧ P.SameBlock b y) := fun h ↦ hnot (Or.inr (Or.inl h))
  have hnyx : ¬ (P.SameBlock a y ∧ P.SameBlock b x) := fun h ↦ hnot (Or.inr (Or.inr h))
  rcases hac with hac | ⟨hax, hcy⟩ | ⟨hay, hcx⟩ <;> rcases hbd with hbd | ⟨hbx, hdy⟩ | ⟨hby, hdx⟩
  · exact hnab (_root_.Finpartition.isNoncrossing_iff_sameBlock.1 hP a ha b hb c hc d hd
      hab hbc hcd hac hbd)
  · exact adj_cross_right hP ha hb hc hd hx hy hab hbc hcd hac hbx hdy
      (fun h ↦ hnab (h.trans hbx.symm)) (fun h ↦ hnyx ⟨h, hbx⟩) hnab hl hr
  · exact adj_cross_right hP ha hb hc hd hy hx hab hbc hcd hac hby hdx
      (fun h ↦ hnab (h.trans hby.symm)) (fun h ↦ hnxy ⟨h, hby⟩) hnab
      (fun w hw h1 h2 ↦ (hl w hw h2 h1).symm) (fun w hw h1 h2 ↦ (hr w hw h2 h1).symm)
  · exact adj_cross_left hP ha hb hc hd hx hy hab hbc hcd hbd hax hcy
      (fun h ↦ hnab (hax.trans h.symm)) (fun h ↦ hnxy ⟨hax, h⟩) hnab hl hr
  · exact hnab (hax.trans hbx.symm)
  · exact hnxy ⟨hax, hby⟩
  · exact adj_cross_left hP ha hb hc hd hy hx hab hbc hcd hbd hay hcx
      (fun h ↦ hnab (hay.trans h.symm)) (fun h ↦ hnyx ⟨hay, h⟩) hnab
      (fun w hw h1 h2 ↦ (hl w hw h2 h1).symm) (fun w hw h1 h2 ↦ (hr w hw h2 h1).symm)
  · exact hnyx ⟨hay, hbx⟩
  · exact hnab (hay.trans hby.symm)

private def vcompStepSet (m k n t : ℕ) : Finset (Fin (m + 2 * k + n)) :=
  univ.filter fun p : Fin (m + 2 * k + n) ↦ p.1 < m + (k - t) ∨ m + k + t ≤ p.1

private def vcompUIdx {m k n : ℕ} (t : Fin k) : Fin (m + 2 * k + n) :=
  ⟨m + (k - (t.1 + 1)), by omega⟩

private def vcompVIdx {m k n : ℕ} (t : Fin k) : Fin (m + 2 * k + n) :=
  ⟨m + k + t.1, by omega⟩

private def vcompBaseMap (m k n : ℕ) (p : Fin (m + 2 * k + n)) :
    (Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin n) :=
  if hp : p.1 < m + k then Sum.inl ((boundaryEquiv m k).symm ⟨p.1, hp⟩)
  else Sum.inr ((boundaryEquiv k n).symm ⟨p.1 - (m + k), by omega⟩)

private def vcompSumSetoid {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) :
    Setoid ((Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin n)) where
  r
    | Sum.inl u, Sum.inl u' => π.SameBlock u u'
    | Sum.inr v, Sum.inr v' => σ.SameBlock v v'
    | _, _ => False
  iseqv :=
    { refl := by
        rintro (u | v)
        exacts [π.sameBlock_refl (mem_univ u), σ.sameBlock_refl (mem_univ v)]
      symm := by rintro (u | v) (u' | v') h; exacts [h.symm, h, h, h.symm]
      trans := by
        rintro (u | v) (u' | v') (u'' | v'') h1 h2
        · exact h1.trans h2
        · exact False.elim h2
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h2
        · exact h1.trans h2 }

private def vcompMidSetoid {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) :
    ℕ → Setoid (Fin (m + 2 * k + n))
  | 0 => (vcompSumSetoid π σ).comap (vcompBaseMap m k n)
  | t + 1 =>
    if ht : t < k then
      vcompMidSetoid π σ t ⊔ Setoid.pairSetoid (vcompUIdx ⟨t, ht⟩) (vcompVIdx ⟨t, ht⟩)
    else
      vcompMidSetoid π σ t

private lemma vcompMidSetoid_succ_lt {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n)
    {t : ℕ} (ht : t < k) :
    vcompMidSetoid π σ (t + 1) =
      vcompMidSetoid π σ t ⊔ Setoid.pairSetoid (vcompUIdx ⟨t, ht⟩) (vcompVIdx ⟨t, ht⟩) :=
  dite_eq_left ht

private lemma vcompMidSetoid_succ_ge {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n)
    {t : ℕ} (ht : ¬ t < k) :
    vcompMidSetoid π σ (t + 1) = vcompMidSetoid π σ t :=
  dite_eq_right ht

/-- Vertical composition `vcomp` preserves `TwoRow.IsNoncrossing`. -/
theorem isNoncrossing_vcomp {m k n : ℕ} {π : TwoRow m k} {σ : TwoRow k n}
    (hπ : π.IsNoncrossing) (hσ : σ.IsNoncrossing) : (vcomp π σ).IsNoncrossing := by
  have hstep : ∀ t : ℕ, t ≤ k →
      ∃ P : _root_.Finpartition (vcompStepSet m k n t), P.IsNoncrossing ∧
        ∀ a ∈ vcompStepSet m k n t, ∀ b ∈ vcompStepSet m k n t,
          (P.SameBlock a b ↔ (vcompMidSetoid π σ t).r a b) := by
    intro t ht
    induction t with
    | zero =>
      let P0 := ofSubtypeSetoid (vcompStepSet m k n 0) ((vcompMidSetoid π σ 0).comap Subtype.val)
      have hP0_sb : ∀ a ∈ vcompStepSet m k n 0, ∀ b ∈ vcompStepSet m k n 0,
          (P0.SameBlock a b ↔ (vcompMidSetoid π σ 0).r a b) := fun a ha b hb ↦
        sameBlock_ofSubtypeSetoid_iff (s := vcompStepSet m k n 0)
          (r := (vcompMidSetoid π σ 0).comap Subtype.val) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
      refine ⟨P0, ?_, hP0_sb⟩
      rw [_root_.Finpartition.isNoncrossing_iff_sameBlock]
      intro a ha b hb c hc d hd hab hbc hcd hac hbd
      rw [hP0_sb a ha c hc] at hac
      rw [hP0_sb b hb d hd] at hbd
      rw [hP0_sb a ha b hb]
      change (vcompSumSetoid π σ).r (vcompBaseMap m k n a) (vcompBaseMap m k n c) at hac
      change (vcompSumSetoid π σ).r (vcompBaseMap m k n b) (vcompBaseMap m k n d) at hbd
      change (vcompSumSetoid π σ).r (vcompBaseMap m k n a) (vcompBaseMap m k n b)
      dsimp only [vcompBaseMap] at hac hbd ⊢
      by_cases ha1 : a.1 < m + k <;> by_cases hc1 : c.1 < m + k
      · rw [dite_eq_left ha1, dite_eq_left hc1] at hac
        have hb1 : b.1 < m + k := lt_of_lt_of_le hbc hc1.le
        have hd1 : d.1 < m + k := by
          by_contra hd1
          rw [dite_eq_left hb1, dite_eq_right hd1] at hbd
          exact hbd
        rw [dite_eq_left hb1, dite_eq_left hd1] at hbd
        rw [dite_eq_left ha1, dite_eq_left hb1]
        refine isNoncrossing_iff_sameBlock.1 hπ _ _ _ _ ?_ ?_ ?_ hac hbd <;>
          simp only [Equiv.apply_symm_apply]
        exacts [hab, hbc, hcd]
      · rw [dite_eq_left ha1, dite_eq_right hc1] at hac; exact False.elim hac
      · rw [dite_eq_right ha1, dite_eq_left hc1] at hac; exact False.elim hac
      · rw [dite_eq_right ha1, dite_eq_right hc1] at hac
        have hb1 : ¬ b.1 < m + k := fun h ↦ ha1 ((Fin.lt_def.1 hab).trans h)
        have hd1 : ¬ d.1 < m + k := fun h ↦ hc1 ((Fin.lt_def.1 hcd).trans h)
        rw [dite_eq_right hb1, dite_eq_right hd1] at hbd
        rw [dite_eq_right ha1, dite_eq_right hb1]
        refine isNoncrossing_iff_sameBlock.1 hσ _ _ _ _ ?_ ?_ ?_ hac hbd <;>
          simp only [Equiv.apply_symm_apply, Fin.lt_def]
        · exact Nat.sub_lt_sub_right (not_lt.1 ha1) hab
        · exact Nat.sub_lt_sub_right (not_lt.1 hb1) hbc
        · exact Nat.sub_lt_sub_right (not_lt.1 hc1) hcd
    | succ t ih =>
      have ht_lt : t < k := by omega
      obtain ⟨P, hP_nc, hP_sb⟩ := ih (by omega)
      let u := vcompUIdx (m := m) (n := n) ⟨t, ht_lt⟩
      let v := vcompVIdx (m := m) (n := n) ⟨t, ht_lt⟩
      have hu : u ∈ vcompStepSet m k n t := by
        simp only [vcompStepSet, mem_filter, mem_univ, true_and, u, vcompUIdx]; left; omega
      have hv : v ∈ vcompStepSet m k n t := by
        simp only [vcompStepSet, mem_filter, mem_univ, true_and, v, vcompVIdx]; right; omega
      have huv : u < v := Fin.lt_def.2 (by dsimp [u, v, vcompUIdx, vcompVIdx]; omega)
      have hadj : ∀ z ∈ vcompStepSet m k n t, ¬ (u < z ∧ z < v) := fun z hz ⟨h1, h2⟩ ↦ by
        simp only [vcompStepSet, mem_filter, mem_univ, true_and] at hz
        have : u.1 < z.1 := h1; have : z.1 < v.1 := h2
        dsimp [u, v, vcompUIdx, vcompVIdx] at *; omega
      let Q := P ⊔ pairPartition (vcompStepSet m k n t) u v
        (insert_subset hu (singleton_subset_iff.2 hv))
      have hsub : vcompStepSet m k n (t + 1) ⊆ vcompStepSet m k n t := fun z hz ↦ by
        simp only [vcompStepSet, mem_filter, mem_univ, true_and] at hz ⊢; omega
      have hQ_nc : Q.IsNoncrossing :=
        isNoncrossing_sup_pairPartition_of_adj hP_nc
          (insert_subset hu (singleton_subset_iff.2 hv)) huv hadj
      refine ⟨restrictPartition hsub Q, isNoncrossing_restrictSet hsub hQ_nc, ?_⟩
      intro a ha b hb
      rw [sameBlock_restrictPartition_iff hsub Q ha hb, sameBlock_sup_pairPartition_iff,
        vcompMidSetoid_succ_lt π σ ht_lt, Setoid.sup_pairSetoid_r_iff]
      simp only [hP_sb a (hsub ha) b (hsub hb), hP_sb a (hsub ha) u hu, hP_sb b (hsub hb) v hv,
        hP_sb a (hsub ha) v hv, hP_sb b (hsub hb) u hu]
      rfl
  obtain ⟨Pk, hPk_nc, hPk_sb⟩ := hstep k le_rfl
  let col : Fin (m + 2 * k + n) → ThreeRow m k n :=
    fun p ↦ Sum.elim topMidIncl midBotIncl (vcompBaseMap m k n p)
  have hbm_u : ∀ t : Fin k, vcompBaseMap m k n (vcompUIdx t) = Sum.inl (Sum.inr t) := fun t ↦ by
    have hlt : (vcompUIdx (m := m) (n := n) t).1 < m + k := by dsimp [vcompUIdx]; omega
    rw [vcompBaseMap, dite_eq_left hlt]
    congr 1; apply (boundaryEquiv m k).symm_apply_eq.2
    ext; simp [vcompUIdx, Fin.val_rev]
  have hbm_v : ∀ t : Fin k, vcompBaseMap m k n (vcompVIdx t) = Sum.inr (Sum.inl t) := fun t ↦ by
    have hge : ¬ (vcompVIdx (m := m) (n := n) t).1 < m + k := by dsimp [vcompVIdx]; omega
    rw [vcompBaseMap, dite_eq_right hge]
    congr 1; apply (boundaryEquiv k n).symm_apply_eq.2
    ext; simp [vcompVIdx]
  have hmono : ∀ s t : ℕ, s ≤ t → vcompMidSetoid π σ s ≤ vcompMidSetoid π σ t := by
    intro s t hst
    induction t with
    | zero =>
      have hs0 : s = 0 := by omega
      subst hs0; exact le_rfl
    | succ t iht =>
      by_cases hle : s ≤ t
      · intro a b hab
        have h1 := iht hle hab
        by_cases ht : t < k
        · rw [vcompMidSetoid_succ_lt π σ ht]; exact Setoid.le_def.1 le_sup_left h1
        · rw [vcompMidSetoid_succ_ge π σ ht]; exact h1
      · have hst' : s = t + 1 := by omega
        subst hst'; exact le_rfl
  have hrel : ∀ p q : Fin (m + 2 * k + n),
      (vcompMidSetoid π σ k).r p q ↔ jointSetoid π σ (col p) (col q) := by
    intro p q
    have hle : ∀ t : ℕ, t ≤ k → vcompMidSetoid π σ t ≤ (jointSetoid π σ).comap col := by
      intro t ht
      induction t with
      | zero =>
        intro a b hab
        change (vcompSumSetoid π σ).r (vcompBaseMap m k n a) (vcompBaseMap m k n b) at hab
        change jointSetoid π σ (col a) (col b)
        dsimp only [col]
        rcases h1 : vcompBaseMap m k n a with ua | va <;>
          rcases h2 : vcompBaseMap m k n b with ub | vb <;> rw [h1, h2] at hab
        · exact jointSetoid_topMid π σ hab
        · exact False.elim hab
        · exact False.elim hab
        · exact jointSetoid_midBot π σ hab
      | succ t ih =>
        have ht_lt : t < k := by omega
        rw [vcompMidSetoid_succ_lt π σ ht_lt, sup_le_iff, Setoid.pairSetoid_le_iff]
        have huv_c : col (vcompUIdx (m := m) (n := n) ⟨t, ht_lt⟩) =
            col (vcompVIdx (m := m) (n := n) ⟨t, ht_lt⟩) := by
          simp only [col, hbm_u, hbm_v, Sum.elim_inl, Sum.elim_inr,
            topMidIncl_inr, midBotIncl_inl]
        exact ⟨ih (by omega), show jointSetoid π σ (col _) (col _) by rw [huv_c]⟩
    refine ⟨fun h ↦ hle k le_rfl h, fun h ↦ ?_⟩
    let liftW : ThreeRow m k n → Fin (m + 2 * k + n)
      | Sum.inl i => ⟨i.1, by omega⟩
      | Sum.inr (Sum.inl j) => vcompUIdx j
      | Sum.inr (Sum.inr l) => ⟨m + 2 * k + (n - (l.1 + 1)), by omega⟩
    have hmid_uv : ∀ t : Fin k, (vcompMidSetoid π σ k).r (vcompUIdx t) (vcompVIdx t) := fun t ↦
      hmono (t.1 + 1) k t.2 (by
        rw [vcompMidSetoid_succ_lt π σ t.2]
        exact Setoid.le_def.1 le_sup_right (Setoid.pairSetoid_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hcol_lift : ∀ x : Fin (m + 2 * k + n),
        (vcompMidSetoid π σ k).r x (liftW (col x)) := fun x ↦ by
      dsimp only [col]
      rcases hx : vcompBaseMap m k n x with (i | j) | (j | l)
      · have hx1 : x.1 < m + k := by by_contra hc; simp [vcompBaseMap, hc] at hx
        rw [vcompBaseMap, dite_eq_left hx1] at hx
        have hi := (boundaryEquiv m k).symm_apply_eq.1 (Sum.inl.inj hx)
        have hxi : x = liftW (Sum.inl i) := by
          ext; simpa [liftW] using congrArg Fin.val hi
        rw [Sum.elim_inl, topMidIncl_inl, ← hxi]
      · have hx1 : x.1 < m + k := by by_contra hc; simp [vcompBaseMap, hc] at hx
        rw [vcompBaseMap, dite_eq_left hx1] at hx
        have hj := (boundaryEquiv m k).symm_apply_eq.1 (Sum.inl.inj hx)
        have hxj : x = vcompUIdx j := by
          have hv := congrArg Fin.val hj
          ext; simp [vcompUIdx, Fin.val_rev] at hv ⊢; omega
        rw [Sum.elim_inl, topMidIncl_inr]
        change (vcompMidSetoid π σ k).r x (vcompUIdx j)
        rw [hxj]
      · have hx1 : ¬ x.1 < m + k := by intro hc; simp [vcompBaseMap, hc] at hx
        rw [vcompBaseMap, dite_eq_right hx1] at hx
        have hj := (boundaryEquiv k n).symm_apply_eq.1 (Sum.inr.inj hx)
        have hxj : x = vcompVIdx j := by
          have hv := congrArg Fin.val hj
          ext; simp [vcompVIdx] at hv ⊢; omega
        rw [Sum.elim_inr, midBotIncl_inl]
        change (vcompMidSetoid π σ k).r x (vcompUIdx j)
        rw [hxj]; exact Setoid.symm' _ (hmid_uv j)
      · have hx1 : ¬ x.1 < m + k := by intro hc; simp [vcompBaseMap, hc] at hx
        rw [vcompBaseMap, dite_eq_right hx1] at hx
        have hl := (boundaryEquiv k n).symm_apply_eq.1 (Sum.inr.inj hx)
        have hxl : x = liftW (Sum.inr (Sum.inr l)) := by
          have hv := congrArg Fin.val hl
          ext; simp [liftW, Fin.val_rev] at hv ⊢; omega
        rw [Sum.elim_inr, midBotIncl_inr, ← hxl]
    let R' : Setoid (ThreeRow m k n) := (vcompMidSetoid π σ k).comap liftW
    have hR'_le : jointSetoid π σ ≤ R' := (jointSetoid_le_iff π σ R').2
      ⟨fun u1 u2 hu ↦ by
        have hbm_t : ∀ u : Fin m ⊕ Fin k,
            vcompBaseMap m k n (liftW (topMidIncl u)) = Sum.inl u := by
          rintro (i | j)
          · simp only [topMidIncl_inl]
            rw [vcompBaseMap, dite_eq_left (by dsimp only [liftW]; omega)]
            congr 1; apply (boundaryEquiv m k).symm_apply_eq.2; ext; simp [liftW]
          · simpa only [topMidIncl_inr] using hbm_u j
        exact hmono 0 k (Nat.zero_le k) (by
          change (vcompSumSetoid π σ).r (vcompBaseMap m k n _) (vcompBaseMap m k n _)
          rw [hbm_t u1, hbm_t u2]; exact hu),
       fun u1 u2 hu ↦ by
        let p : Fin k ⊕ Fin n → Fin (m + 2 * k + n)
          | Sum.inl j => vcompVIdx j
          | Sum.inr l => liftW (midBotIncl (Sum.inr l))
        have hbm_b : ∀ u : Fin k ⊕ Fin n, vcompBaseMap m k n (p u) = Sum.inr u := by
          rintro (j | l)
          · exact hbm_v j
          · simp only [p, midBotIncl_inr]
            rw [vcompBaseMap, dite_eq_right (by dsimp only [liftW]; omega)]
            congr 1; apply (boundaryEquiv k n).symm_apply_eq.2
            ext; simp [liftW, Fin.val_rev]; omega
        have hp12 : (vcompMidSetoid π σ k).r (p u1) (p u2) := hmono 0 k (Nat.zero_le k) (by
          change (vcompSumSetoid π σ).r (vcompBaseMap m k n _) (vcompBaseMap m k n _)
          rw [hbm_b u1, hbm_b u2]; exact hu)
        have hl : ∀ u : Fin k ⊕ Fin n, (vcompMidSetoid π σ k).r (liftW (midBotIncl u)) (p u) :=
          by
            rintro (j | l)
            · simpa only [midBotIncl_inl] using hmid_uv j
            · exact (vcompMidSetoid π σ k).refl' _
        exact (vcompMidSetoid π σ k).trans' (hl u1)
          ((vcompMidSetoid π σ k).trans' hp12 (Setoid.symm' _ (hl u2)))⟩
    exact (vcompMidSetoid π σ k).trans' (hcol_lift p)
      ((vcompMidSetoid π σ k).trans' (hR'_le h) (Setoid.symm' _ (hcol_lift q)))
  rw [isNoncrossing_iff_sameBlock]
  intro a b c d hab hbc hcd hac hbd
  let toOut : Fin (m + n) → Fin (m + 2 * k + n) := fun q ↦
    if hq : q.1 < m then ⟨q.1, by omega⟩ else ⟨q.1 + 2 * k, by omega⟩
  have htoOut_mem : ∀ q : Fin (m + n), toOut q ∈ vcompStepSet m k n k := fun q ↦ by
    simp only [vcompStepSet, mem_filter, mem_univ, true_and, Nat.sub_self, add_zero, toOut]
    split_ifs <;> dsimp only <;> omega
  have htoOut_mono : StrictMono toOut := fun q1 q2 hq ↦ Fin.lt_def.2 (by
    have hq' : q1.1 < q2.1 := hq
    dsimp only [toOut]
    split_ifs <;> dsimp only <;> omega)
  have htoOut_col : ∀ u : Fin m ⊕ Fin n, col (toOut (boundaryEquiv m n u)) = outerIncl u := by
    rintro (i | j)
    · have hbm : vcompBaseMap m k n (toOut (boundaryEquiv m n (Sum.inl i))) =
          Sum.inl (Sum.inl i) := by
        simp only [boundaryEquiv_inl, toOut, Fin.val_castAdd, dite_eq_left i.2, vcompBaseMap,
          dite_eq_left (by omega : i.1 < m + k)]
        congr 1; apply (boundaryEquiv m k).symm_apply_eq.2; ext; simp
      simp only [col, hbm, Sum.elim_inl, topMidIncl_inl, outerIncl_inl]
    · have hnot : ¬ (Fin.natAdd m j.rev).1 < m := by simp [Fin.val_natAdd]
      have hge : ¬ (toOut (boundaryEquiv m n (Sum.inr j))).1 < m + k := by
        simp only [boundaryEquiv_inr, toOut, dite_eq_right hnot, Fin.val_natAdd]; omega
      have hbm : vcompBaseMap m k n (toOut (boundaryEquiv m n (Sum.inr j))) =
          Sum.inr (Sum.inr j) := by
        rw [vcompBaseMap, dite_eq_right hge]
        congr 1; apply (boundaryEquiv k n).symm_apply_eq.2; ext
        simp [boundaryEquiv_inr, toOut, Fin.val_natAdd, Fin.val_rev]; omega
      simp only [col, hbm, Sum.elim_inr, midBotIncl_inr, outerIncl_inr]
  have hbridge : ∀ u v : Fin m ⊕ Fin n, (vcomp π σ).SameBlock u v ↔
      Pk.SameBlock (toOut (boundaryEquiv m n u)) (toOut (boundaryEquiv m n v)) := fun u v ↦ by
    rw [sameBlock_vcomp_iff, hPk_sb _ (htoOut_mem _) _ (htoOut_mem _), hrel,
      htoOut_col u, htoOut_col v]
  rw [hbridge] at hac hbd ⊢
  exact _root_.Finpartition.isNoncrossing_iff_sameBlock.1 hPk_nc _ (htoOut_mem _) _ (htoOut_mem _)
    _ (htoOut_mem _) _ (htoOut_mem _) (htoOut_mono hab) (htoOut_mono hbc) (htoOut_mono hcd)
    hac hbd

end BoundaryNoncrossing

section NoncrossingCategories

/-- Bigraded family `NC` of noncrossing two-row set partitions. -/
def noncrossingPartitions (m n : ℕ) : Set (TwoRow m n) :=
  {π | π.IsNoncrossing}

/-- Bigraded family `NC_2` of noncrossing two-row pair partitions. -/
def noncrossingPairPartitions (m n : ℕ) : Set (TwoRow m n) :=
  {π | π.IsNoncrossing ∧ π.IsPairing}

/-- Membership in `noncrossingPartitions m n` means `π.IsNoncrossing`. -/
@[grind =]
theorem mem_noncrossingPartitions_iff {m n : ℕ} (π : TwoRow m n) :
    π ∈ noncrossingPartitions m n ↔ π.IsNoncrossing := by
  rfl

/-- Membership in `noncrossingPairPartitions m n` means `π.IsNoncrossing ∧ π.IsPairing`. -/
@[grind =]
theorem mem_noncrossingPairPartitions_iff {m n : ℕ} (π : TwoRow m n) :
    π ∈ noncrossingPairPartitions m n ↔ π.IsNoncrossing ∧ π.IsPairing := by
  rfl

/-- The family `noncrossingPartitions` (`NC`) of noncrossing two-row partitions forms a category
of partitions. -/
theorem isPartitionCategory_noncrossingPartitions :
    IsPartitionCategory noncrossingPartitions where
  id_mem := isNoncrossing_idPartition 1
  pairCap_mem := isNoncrossing_pairCap
  hconcat_mem hπ hσ := isNoncrossing_hconcat hπ hσ
  vcomp_mem hπ hσ := isNoncrossing_vcomp hπ hσ
  flip_mem hπ := isNoncrossing_flip hπ

/-- `noncrossingPartitions` (`NC`) is not a classical category of partitions because it omits
`swapPartition`. -/
theorem not_isClassicalPartitionCategory_noncrossingPartitions :
    ¬ IsClassicalPartitionCategory noncrossingPartitions :=
  fun h ↦ not_isNoncrossing_swapPartition h.swap_mem

/-- The family `noncrossingPairPartitions` (`NC_2`) of noncrossing pair partitions forms a
category of partitions. -/
theorem isPartitionCategory_noncrossingPairPartitions :
    IsPartitionCategory noncrossingPairPartitions where
  id_mem := ⟨isPartitionCategory_noncrossingPartitions.id_mem,
    (mem_pairPartitions_iff _).1 isPartitionCategory_pairPartitions.id_mem⟩
  pairCap_mem := ⟨isPartitionCategory_noncrossingPartitions.pairCap_mem,
    (mem_pairPartitions_iff _).1 isPartitionCategory_pairPartitions.pairCap_mem⟩
  hconcat_mem hπ hσ := ⟨isPartitionCategory_noncrossingPartitions.hconcat_mem hπ.1 hσ.1,
    (mem_pairPartitions_iff _).1
      (isPartitionCategory_pairPartitions.hconcat_mem
        ((mem_pairPartitions_iff _).2 hπ.2) ((mem_pairPartitions_iff _).2 hσ.2))⟩
  vcomp_mem hπ hσ := ⟨isPartitionCategory_noncrossingPartitions.vcomp_mem hπ.1 hσ.1,
    (mem_pairPartitions_iff _).1
      (isPartitionCategory_pairPartitions.vcomp_mem
        ((mem_pairPartitions_iff _).2 hπ.2) ((mem_pairPartitions_iff _).2 hσ.2))⟩
  flip_mem hπ := ⟨isPartitionCategory_noncrossingPartitions.flip_mem hπ.1,
    (mem_pairPartitions_iff _).1
      (isPartitionCategory_pairPartitions.flip_mem ((mem_pairPartitions_iff _).2 hπ.2))⟩

/-- `noncrossingPairPartitions` (`NC_2`) is not a classical category of partitions because it
omits `swapPartition`. -/
theorem not_isClassicalPartitionCategory_noncrossingPairPartitions :
    ¬ IsClassicalPartitionCategory noncrossingPairPartitions :=
  fun h ↦ not_isNoncrossing_swapPartition h.swap_mem.1

/-- Strict inclusion `noncrossingPairPartitions 1 1 ≠ noncrossingPartitions 1 1` witnessed by
the discrete singleton partition `⊥`. -/
theorem noncrossingPairPartitions_ne_noncrossingPartitions :
    noncrossingPairPartitions 1 1 ≠ noncrossingPartitions 1 1 := by
  intro h
  have hbot_nc : (⊥ : TwoRow 1 1) ∈ noncrossingPartitions 1 1 := by
    rw [mem_noncrossingPartitions_iff, isNoncrossing_iff_sameBlock]
    intro a b c d hab hbc hcd
    have ha := (boundaryEquiv 1 1 a).2
    have hd := (boundaryEquiv 1 1 d).2
    have h1 : (boundaryEquiv 1 1 a).1 < (boundaryEquiv 1 1 b).1 := hab
    have h2 : (boundaryEquiv 1 1 b).1 < (boundaryEquiv 1 1 c).1 := hbc
    have h3 : (boundaryEquiv 1 1 c).1 < (boundaryEquiv 1 1 d).1 := hcd
    omega
  have hbot : (⊥ : TwoRow 1 1) ∈ noncrossingPairPartitions 1 1 := h.symm ▸ hbot_nc
  have hmem : ({Sum.inl (0 : Fin 1)} : Finset (Fin 1 ⊕ Fin 1)) ∈ (⊥ : TwoRow 1 1).parts :=
    mem_bot_iff.2 ⟨Sum.inl 0, mem_univ _, rfl⟩
  have hcard := isPairing_iff.1 ((mem_noncrossingPairPartitions_iff _).1 hbot).2 _ hmem
  simp at hcard

/-- Strict inclusion `noncrossingPartitions 2 2 ≠ allPartitions 2 2` witnessed by
`swapPartition`. -/
theorem noncrossingPartitions_ne_allPartitions :
    noncrossingPartitions 2 2 ≠ allPartitions 2 2 := by
  intro h
  have hswap : swapPartition ∈ noncrossingPartitions 2 2 :=
    h.symm ▸ mem_allPartitions 2 2 swapPartition
  exact not_isNoncrossing_swapPartition ((mem_noncrossingPartitions_iff _).1 hswap)

end NoncrossingCategories

end TwoRow

end

end PaperLib.Finpartition
