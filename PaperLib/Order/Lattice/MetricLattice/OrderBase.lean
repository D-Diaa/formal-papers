/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.MetricLattice.Basic

import Mathlib.Tactic.Linarith

/-!
# Closedness of Complete Metric Irreducibles and Order $R$-Bases

This module develops $R$-bases (`PaperLib.Metric.IsRBaseOn`, `PaperLib.Metric.IsRBase`,
`PaperLib.Metric.IsOrderBase`) and topological approximation and closedness properties of the set
`PaperLib.Metric.cmli` of completely `d`-irreducible elements in a complete lattice:

1. **Closedness of `PaperLib.Metric.cmli`**: `PaperLib.Metric.isClosed_cmli` proves that in any
   complete lattice equipped with a pseudometric, the set `PaperLib.Metric.cmli α` is topologically
   closed (and `PaperLib.Metric.isClosed_cmli_of_pseudoMetricSpace` exposes the same result for any
   explicit `PseudoMetricSpace` structure).
2. **$R$-bases and approximation of `PaperLib.Metric.cmli`**: `PaperLib.Metric.IsRBaseOn`,
   `PaperLib.Metric.IsRBase`, `PaperLib.Metric.IsOrderBase`,
   `PaperLib.Metric.IsRBase.exists_dist_lt_of_mem_cmli` (every element of `cmli α` lies within
   `R + δ` of `B` for every `δ > 0`), `PaperLib.Metric.IsOrderBase.cmli_subset_closure` (every
   $0$-base has `cmli α ⊆ closure B`), and
   `PaperLib.Metric.IsOrderBase.erase_of_not_isWeakSupIrred` (removing an element that is not
   weakly join-irreducible from a $0$-base preserves the $0$-base property).

## Main declarations

- `PaperLib.Metric.IsRBaseOn`, `PaperLib.Metric.IsRBase`, `PaperLib.Metric.IsOrderBase`,
  `PaperLib.Metric.isRBaseOn_iff_sSup`, `PaperLib.Metric.isRBase_iff_sSup`,
  `PaperLib.Metric.isOrderBase_iff_sSup`.
- `PaperLib.Metric.isClosed_cmli`, `PaperLib.Metric.isClosed_cmli_of_pseudoMetricSpace`.
- `PaperLib.Metric.IsRBase.exists_dist_lt_of_mem_cmli`,
  `PaperLib.Metric.IsOrderBase.cmli_subset_closure`,
  `PaperLib.Metric.IsOrderBase.erase_of_not_isWeakSupIrred`.

## References

- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications, vol. 25, American Mathematical
  Society, 1940, `doi:10.1090/coll/025`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`, ISBN `0-521-78451-4`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
-/

public section

open Set

namespace PaperLib

namespace Metric

/-! ### Closedness of `PaperLib.Metric.cmli` -/

section ClosedCmli

/-- In any complete lattice equipped with a `PseudoMetricSpace`, the subset `PaperLib.Metric.cmli α`
of completely `d`-irreducible elements is topologically closed. -/
theorem isClosed_cmli {α : Type*} [CompleteLattice α] [PseudoMetricSpace α] :
    IsClosed (cmli α) := by
  rw [← closure_subset_iff_isClosed]
  intro p hp S hS
  have hbdd_p : BddBelow ((fun f ↦ dist p f) '' S) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq_mem, hqp⟩ := _root_.Metric.mem_closure_iff.mp hp (ε / 2) (half_pos hε)
  have hq : IsCompleteDistIrred q := hq_mem
  have hinf_le : sInf ((fun f ↦ dist p f) '' S) ≤
      sInf ((fun f ↦ dist q f) '' S) + dist p q := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨f, hfS, rfl⟩
    have htri : dist p f ≤ dist p q + dist q f := dist_triangle p q f
    have hinf_f : sInf ((fun g ↦ dist p g) '' S) ≤ dist p f := csInf_le hbdd_p ⟨f, hfS, rfl⟩
    linarith
  have hq_step : sInf ((fun f ↦ dist q f) '' S) ≤ dist q (sSup S) := hq S hS
  have hsup_tri : dist q (sSup S) ≤ dist p (sSup S) + dist p q := by
    rw [add_comm, ← dist_comm q p]
    exact dist_triangle q p (sSup S)
  linarith

/-- Explicit-pseudometric version of `PaperLib.Metric.isClosed_cmli`. -/
theorem isClosed_cmli_of_pseudoMetricSpace {α : Type*} [CompleteLattice α]
    (pm : PseudoMetricSpace α) :
    @IsClosed α pm.toUniformSpace.toTopologicalSpace (@cmli α _ pm.toDist) :=
  @isClosed_cmli α _ pm

/-- In any join-semilattice equipped with a `PseudoMetricSpace`, the subset of `d`-irreducible
elements is topologically closed. -/
theorem isClosed_setOf_isDistIrred {α : Type*} [SemilatticeSup α] [PseudoMetricSpace α] :
    IsClosed {p : α | IsDistIrred p} := by
  rw [← closure_subset_iff_isClosed]
  intro p hp f g
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq, hqp⟩ := _root_.Metric.mem_closure_iff.mp hp (ε / 2) (half_pos hε)
  have h1f : dist p f ≤ dist q f + dist p q := by linarith [dist_triangle p q f]
  have h1g : dist p g ≤ dist q g + dist p q := by linarith [dist_triangle p q g]
  have h1 : min (dist p f) (dist p g) ≤ min (dist q f) (dist q g) + dist p q := by
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans h1f) ((min_le_right _ _).trans h1g)
  have h2 : min (dist q f) (dist q g) ≤ dist q (f ⊔ g) := hq f g
  have h3 : dist q (f ⊔ g) ≤ dist p (f ⊔ g) + dist p q := by
    rw [add_comm, ← dist_comm q p]
    exact dist_triangle q p (f ⊔ g)
  linarith

end ClosedCmli

/-! ### Order `R`-bases and approximation of `PaperLib.Metric.cmli` -/

section RBase

variable {α : Type*}

/-- A subset `B : Set α` of a preorder `α` is an `R`-base with respect to `d : α → α → ℝ`
if every `f : α` lies within distance `≤ R` of the join (least upper bound) of some nonempty
subset `S ⊆ B`. -/
@[expose]
def IsRBaseOn [Preorder α] (d : α → α → ℝ) (R : ℝ) (B : Set α) : Prop :=
  ∀ f : α, ∃ S ⊆ B, S.Nonempty ∧ ∃ s : α, IsLUB S s ∧ d f s ≤ R

/-- Definitional unfolding of `PaperLib.Metric.IsRBaseOn`. -/
lemma isRBaseOn_def [Preorder α] (d : α → α → ℝ) (R : ℝ) (B : Set α) :
    IsRBaseOn d R B =
      ∀ f : α, ∃ S ⊆ B, S.Nonempty ∧ ∃ s : α, IsLUB S s ∧ d f s ≤ R := rfl

/-- A subset `B : Set α` is an `R`-base with respect to `dist`. -/
@[expose]
def IsRBase [Preorder α] [Dist α] (R : ℝ) (B : Set α) : Prop :=
  IsRBaseOn dist R B

/-- Definitional unfolding of `PaperLib.Metric.IsRBase`. -/
lemma isRBase_def [Preorder α] [Dist α] (R : ℝ) (B : Set α) :
    IsRBase R B = IsRBaseOn dist R B := rfl

/-- A `0`-base in a preordered space with distance `dist`. -/
abbrev IsOrderBase [Preorder α] [Dist α] (B : Set α) : Prop :=
  IsRBase 0 B

/-- Complete-lattice characterization of `PaperLib.Metric.IsRBaseOn` using `sSup`. -/
theorem isRBaseOn_iff_sSup [CompleteLattice α] {d : α → α → ℝ} {R : ℝ} {B : Set α} :
    IsRBaseOn d R B ↔ ∀ f : α, ∃ S ⊆ B, S.Nonempty ∧ d f (sSup S) ≤ R := by
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨S, hSB, hSne, s, hs, hds⟩ := h f
    refine ⟨S, hSB, hSne, ?_⟩
    rwa [hs.sSup_eq]
  · obtain ⟨S, hSB, hSne, hds⟩ := h f
    exact ⟨S, hSB, hSne, sSup S, isLUB_sSup S, hds⟩

/-- Complete-lattice characterization of `PaperLib.Metric.IsRBase` using `sSup`. -/
theorem isRBase_iff_sSup [CompleteLattice α] [Dist α] {R : ℝ} {B : Set α} :
    IsRBase R B ↔ ∀ f : α, ∃ S ⊆ B, S.Nonempty ∧ dist f (sSup S) ≤ R :=
  isRBaseOn_iff_sSup

/-- Complete-lattice characterization of `PaperLib.Metric.IsOrderBase` using `sSup`. -/
theorem isOrderBase_iff_sSup [CompleteLattice α] [MetricSpace α] {B : Set α} :
    IsOrderBase B ↔ ∀ f : α, ∃ S ⊆ B, S.Nonempty ∧ sSup S = f := by
  rw [IsOrderBase, isRBase_iff_sSup]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨S, hSB, hSne, hle⟩ := h f
    exact ⟨S, hSB, hSne, (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm⟩
  · obtain ⟨S, hSB, hSne, rfl⟩ := h f
    exact ⟨S, hSB, hSne, by simp⟩

@[simp]
theorem not_isRBaseOn_empty [Preorder α] [Nonempty α] (d : α → α → ℝ) (R : ℝ) :
    ¬ IsRBaseOn d R (∅ : Set α) := by
  intro h
  obtain ⟨S, hS, ⟨x, hx⟩, _⟩ := h (Classical.arbitrary α)
  exact hS hx

@[simp]
theorem isRBase_univ [CompleteLattice α] [PseudoMetricSpace α] {R : ℝ} (hR : 0 ≤ R) :
    IsRBase R (Set.univ : Set α) :=
  isRBase_iff_sSup.mpr fun f ↦
    ⟨{f}, Set.subset_univ _, Set.singleton_nonempty f, by simpa using hR⟩

theorem isOrderBase_univ [CompleteLattice α] [PseudoMetricSpace α] :
    IsOrderBase (Set.univ : Set α) :=
  isRBase_univ le_rfl

/-- If `B` is an `R`-base of a complete lattice with a pseudometric, then for every `δ > 0`,
every `p ∈ cmli α` satisfies `dist p b < R + δ` for some `b ∈ B`. -/
theorem IsRBase.exists_dist_lt_of_mem_cmli [CompleteLattice α] [PseudoMetricSpace α]
    {R : ℝ} {B : Set α} (hB : IsRBase R B) {δ : ℝ} (hδ : 0 < δ)
    {p : α} (hp : p ∈ cmli α) :
    ∃ b ∈ B, dist p b < R + δ := by
  obtain ⟨S, hSB, hSne, hdp⟩ := isRBase_iff_sSup.mp hB p
  have hinf : sInf ((fun b ↦ dist p b) '' S) ≤ R := (hp S hSne).trans hdp
  have hbdd : BddBelow ((fun b ↦ dist p b) '' S) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
  obtain ⟨_, ⟨b, hbS, rfl⟩, hbp⟩ :=
    (csInf_lt_iff hbdd (hSne.image _)).mp (hinf.trans_lt (lt_add_of_pos_right R hδ))
  exact ⟨b, hSB hbS, hbp⟩

/-- If `B` is a `0`-base of a complete lattice with a pseudometric, then `cmli α ⊆ closure B`. -/
theorem IsOrderBase.cmli_subset_closure [CompleteLattice α] [PseudoMetricSpace α]
    {B : Set α} (hB : IsOrderBase B) :
    cmli α ⊆ closure B := by
  intro p hp
  rw [_root_.Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b, hbB, hpb⟩ := hB.exists_dist_lt_of_mem_cmli hε hp
  exact ⟨b, hbB, by simpa using hpb⟩

/-- Removing an element `b` that is not weakly join-irreducible from a `0`-base of a metric
complete lattice leaves a `0`-base. -/
theorem IsOrderBase.erase_of_not_isWeakSupIrred [CompleteLattice α] [MetricSpace α]
    {B : Set α} (hB : IsOrderBase B) {b : α} (hb : ¬ Order.IsWeakSupIrred b) :
    IsOrderBase (B \ {b}) := by
  rw [isOrderBase_iff_sSup] at hB ⊢
  have hdec : ∃ f g : α, f < b ∧ g < b ∧ f ⊔ g = b := by
    rw [Order.isWeakSupIrred_iff] at hb
    push Not at hb
    rcases hb with ⟨f, g, hfg, hfb, hgb⟩
    exact ⟨f, g, lt_of_le_of_ne (le_sup_left.trans_eq hfg) hfb,
      lt_of_le_of_ne (le_sup_right.trans_eq hfg) hgb, hfg⟩
  obtain ⟨f, g, hfb, hgb, hfg⟩ := hdec
  obtain ⟨Sf, hSfB, hSfne, hSfsup⟩ := hB f
  obtain ⟨Sg, hSgB, _hSgne, hSgsup⟩ := hB g
  have hb_not_Sf : b ∉ Sf := fun hmem ↦ hfb.not_ge ((le_sSup hmem).trans_eq hSfsup)
  have hb_not_Sg : b ∉ Sg := fun hmem ↦ hgb.not_ge ((le_sSup hmem).trans_eq hSgsup)
  let Sb : Set α := Sf ∪ Sg
  have hSb_sub : Sb ⊆ B \ {b} := by
    intro x hx
    rcases hx with hxf | hxg
    · exact ⟨hSfB hxf, fun hxb ↦ hb_not_Sf (hxb ▸ hxf)⟩
    · exact ⟨hSgB hxg, fun hxb ↦ hb_not_Sg (hxb ▸ hxg)⟩
  have hSb_ne : Sb.Nonempty := hSfne.inl
  have hSb_sup : sSup Sb = b := by
    rw [sSup_union, hSfsup, hSgsup, hfg]
  intro y
  obtain ⟨S, hSB, hSne, hSsup⟩ := hB y
  classical
  by_cases hbS : b ∈ S
  · refine ⟨(S \ {b}) ∪ Sb, ?_, hSb_ne.inr, ?_⟩
    · exact Set.union_subset (Set.sdiff_subset_sdiff_left hSB) hSb_sub
    · rw [sSup_union, hSb_sup]
      have hSU : (S \ {b}) ∪ {b} = S := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hbS)
      calc sSup (S \ {b}) ⊔ b
        _ = sSup (S \ {b}) ⊔ sSup {b} := by rw [sSup_singleton]
        _ = sSup ((S \ {b}) ∪ {b}) := (sSup_union).symm
        _ = y := by rw [hSU, hSsup]
  · exact ⟨S, Set.subset_sdiff_singleton hSB hbS, hSne, hSsup⟩

end RBase

end Metric

end PaperLib
