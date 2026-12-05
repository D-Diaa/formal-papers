/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Amenable.UniformRokhlin.SmallBoundary

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Simultaneous Topological Castle Overwrite Step

This module formalizes the simultaneous topological castle overwrite step for open
`(K₁, ε₁)`-invariant small-boundary castles under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), used in the proof of the Kerr–Szabó theorem.

## Main results

* `PaperLib.Dynamics.exists_openSmallBoundaryCastle_step`: topological Rokhlin castle overwrite
  step increasing every invariant probability measure on the support when the remainder exceeds a
  threshold.

## References

* D. Kerr and G. Szabó, *Almost finiteness and the small boundary property*, Communications in
  Mathematical Physics **374** (2020), 1–31, `doi:10.1007/s00220-019-03519-z`.
* D. Kerr, *Dimension, comparison, and almost finiteness*, Journal of the European Mathematical
  Society **22** (2020), 3697–3745, `doi:10.4171/jems/995`.
* E. Lindenstrauss and B. Weiss, *Mean topological dimension*, Israel Journal of Mathematics
  **115**(1) (2000), 1–24, `doi:10.1007/bf02810577`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology symmDiff

namespace PaperLib.Dynamics

/-! ### 4. Simultaneous topological castle overwrite step -/

section CastleStep

private lemma frontier_finset_biUnion_subset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (A : ι → Set X) :
    frontier (⋃ i ∈ s, A i) ⊆ ⋃ i ∈ s, frontier (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      intro x hx
      rcases frontier_union_subset _ _ hx with h | h
      · exact Or.inl h.1
      · exact Or.inr (ih h.2)

private def emptyOpenCastle (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    (K : Finset G) (ε : ℝ) : OpenSmallBoundaryCastle G X K ε where
  numTowers := 0
  shape := Fin.elim0
  base := Fin.elim0
  isFolnerInvariant := fun i ↦ i.elim0
  isOpen_base := fun i ↦ i.elim0
  isSmallSet_frontier_base := fun i ↦ i.elim0
  pairwiseDisjoint := fun i ↦ i.elim0

@[simp]
private lemma emptyOpenCastle_support (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    (K : Finset G) (ε : ℝ) :
    (emptyOpenCastle G X K ε).support = ∅ := by
  rw [OpenSmallBoundaryCastle.support_def]
  simp [emptyOpenCastle]

private def appendOpenCastles {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    {K : Finset G} {ε : ℝ} (C₁ C₂ : OpenSmallBoundaryCastle G X K ε)
    (hdisj : ∀ ⦃i₁ : Fin C₁.numTowers⦄ ⦃s₁ : G⦄ ⦃i₂ : Fin C₂.numTowers⦄ ⦃s₂ : G⦄,
      s₁ ∈ C₁.shape i₁ → s₂ ∈ C₂.shape i₂ →
        Disjoint (s₁ • C₁.base i₁) (s₂ • C₂.base i₂)) :
    OpenSmallBoundaryCastle G X K ε where
  numTowers := C₁.numTowers + C₂.numTowers
  shape := Fin.addCases C₁.shape C₂.shape
  base := Fin.addCases C₁.base C₂.base
  isFolnerInvariant := fun i ↦ by
    induction i using Fin.addCases with
    | left j => simp only [Fin.addCases_left]; exact C₁.isFolnerInvariant j
    | right j => simp only [Fin.addCases_right]; exact C₂.isFolnerInvariant j
  isOpen_base := fun i ↦ by
    induction i using Fin.addCases with
    | left j => simp only [Fin.addCases_left]; exact C₁.isOpen_base j
    | right j => simp only [Fin.addCases_right]; exact C₂.isOpen_base j
  isSmallSet_frontier_base := fun i ↦ by
    induction i using Fin.addCases with
    | left j => simp only [Fin.addCases_left]; exact C₁.isSmallSet_frontier_base j
    | right j => simp only [Fin.addCases_right]; exact C₂.isSmallSet_frontier_base j
  pairwiseDisjoint := by
    intro i₁ i₂ s₁ s₂ hs₁ hs₂ hne
    induction i₁ using Fin.addCases with
    | left j₁ =>
        induction i₂ using Fin.addCases with
        | left j₂ =>
            simp only [Fin.addCases_left] at hs₁ hs₂ ⊢
            refine C₁.pairwiseDisjoint hs₁ hs₂ ?_
            intro heq; apply hne
            rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩; rfl
        | right j₂ =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hs₁ hs₂ ⊢
            exact hdisj hs₁ hs₂
    | right j₁ =>
        induction i₂ using Fin.addCases with
        | left j₂ =>
            simp only [Fin.addCases_right, Fin.addCases_left] at hs₁ hs₂ ⊢
            exact (hdisj hs₂ hs₁).symm
        | right j₂ =>
            simp only [Fin.addCases_right] at hs₁ hs₂ ⊢
            refine C₂.pairwiseDisjoint hs₁ hs₂ ?_
            intro heq; apply hne
            rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩; rfl

private lemma appendOpenCastles_support {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] {K : Finset G} {ε : ℝ} (C₁ C₂ : OpenSmallBoundaryCastle G X K ε)
    (hdisj : ∀ ⦃i₁ : Fin C₁.numTowers⦄ ⦃s₁ : G⦄ ⦃i₂ : Fin C₂.numTowers⦄ ⦃s₂ : G⦄,
      s₁ ∈ C₁.shape i₁ → s₂ ∈ C₂.shape i₂ →
        Disjoint (s₁ • C₁.base i₁) (s₂ • C₂.base i₂)) :
    (appendOpenCastles C₁ C₂ hdisj).support = C₁.support ∪ C₂.support := by
  ext x
  simp only [OpenSmallBoundaryCastle.mem_support_iff, Set.mem_union, appendOpenCastles]
  constructor
  · rintro ⟨i, s, hs, hx⟩
    induction i using Fin.addCases with
    | left j =>
        simp only [Fin.addCases_left] at hs hx
        exact Or.inl ⟨j, s, hs, hx⟩
    | right j =>
        simp only [Fin.addCases_right] at hs hx
        exact Or.inr ⟨j, s, hs, hx⟩
  · rintro (⟨j, s, hs, hx⟩ | ⟨j, s, hs, hx⟩)
    · exact ⟨Fin.castAdd C₂.numTowers j, s, by simpa using hs, by simpa using hx⟩
    · exact ⟨Fin.natAdd C₁.numTowers j, s, by simpa using hs, by simpa using hx⟩

private lemma appendOpenCastles_disjoint_support {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] {K : Finset G} {ε : ℝ} {C₁ C₂ : OpenSmallBoundaryCastle G X K ε}
    (hdisj : ∀ ⦃i₁ : Fin C₁.numTowers⦄ ⦃s₁ : G⦄ ⦃i₂ : Fin C₂.numTowers⦄ ⦃s₂ : G⦄,
      s₁ ∈ C₁.shape i₁ → s₂ ∈ C₂.shape i₂ →
        Disjoint (s₁ • C₁.base i₁) (s₂ • C₂.base i₂)) :
    Disjoint C₁.support C₂.support := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [C₁.mem_support_iff] at hx₁
  rw [C₂.mem_support_iff] at hx₂
  rcases hx₁ with ⟨i₁, s₁, hs₁, hx₁⟩
  rcases hx₂ with ⟨i₂, s₂, hs₂, hx₂⟩
  exact Set.disjoint_left.1 (hdisj hs₁ hs₂) hx₁ hx₂

private def partitionSet {X : Type*} [TopologicalSpace X] (R_int W_sup : Set X) (j : Fin 3) :
    Set X :=
  if j = 0 then W_sup
  else if j = 1 then (closure W_sup)ᶜ ∩ R_int
  else (closure W_sup)ᶜ ∩ (closure R_int)ᶜ

private lemma partitionSet_zero {X : Type*} [TopologicalSpace X] (R_int W_sup : Set X) :
    partitionSet R_int W_sup 0 = W_sup := by
  simp [partitionSet]

private lemma partitionSet_one {X : Type*} [TopologicalSpace X] (R_int W_sup : Set X) :
    partitionSet R_int W_sup 1 = (closure W_sup)ᶜ ∩ R_int := by
  simp [partitionSet]

private lemma partitionSet_two {X : Type*} [TopologicalSpace X] (R_int W_sup : Set X) :
    partitionSet R_int W_sup 2 = (closure W_sup)ᶜ ∩ (closure R_int)ᶜ := by
  simp [partitionSet]

private lemma isOpen_partitionSet {X : Type*} [TopologicalSpace X] {R_int W_sup : Set X}
    (hRo : IsOpen R_int) (hWo : IsOpen W_sup) (j : Fin 3) :
    IsOpen (partitionSet R_int W_sup j) := by
  fin_cases j
  · simpa [partitionSet] using hWo
  · simpa [partitionSet] using isClosed_closure.isOpen_compl.inter hRo
  · simpa [partitionSet] using isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl

private lemma pairwise_disjoint_partitionSet {X : Type*} [TopologicalSpace X]
    (R_int W_sup : Set X) :
    ∀ ⦃j₁ j₂ : Fin 3⦄, j₁ ≠ j₂ →
      Disjoint (partitionSet R_int W_sup j₁) (partitionSet R_int W_sup j₂) := by
  rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hj
  have hjne : j₁ ≠ j₂ := fun h ↦ hj (Fin.ext h)
  interval_cases j₁ <;> interval_cases j₂
  · exact (hjne rfl).elim
  · change Disjoint (partitionSet R_int W_sup 0) (partitionSet R_int W_sup 1)
    rw [partitionSet_zero, partitionSet_one]
    exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx2.1 (subset_closure hx1)
  · change Disjoint (partitionSet R_int W_sup 0) (partitionSet R_int W_sup 2)
    rw [partitionSet_zero, partitionSet_two]
    exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx2.1 (subset_closure hx1)
  · change Disjoint (partitionSet R_int W_sup 1) (partitionSet R_int W_sup 0)
    rw [partitionSet_one, partitionSet_zero]
    exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx1.1 (subset_closure hx2)
  · exact (hjne rfl).elim
  · change Disjoint (partitionSet R_int W_sup 1) (partitionSet R_int W_sup 2)
    rw [partitionSet_one, partitionSet_two]
    exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx2.2 (subset_closure hx1.2)
  · change Disjoint (partitionSet R_int W_sup 2) (partitionSet R_int W_sup 0)
    rw [partitionSet_two, partitionSet_zero]
    exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx1.1 (subset_closure hx2)
  · change Disjoint (partitionSet R_int W_sup 2) (partitionSet R_int W_sup 1)
    rw [partitionSet_two, partitionSet_one]
    exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx1.2 (subset_closure hx2.2)
  · exact (hjne rfl).elim

private lemma isSmallSet_frontier_partitionSet {G X : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X] [MulAction G X]
    {R_int W_sup : Set X} (hRfr : IsSmallSet G (frontier R_int))
    (hWfr : IsSmallSet G (frontier W_sup)) (j : Fin 3) :
    IsSmallSet G (frontier (partitionSet R_int W_sup j)) := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · change IsSmallSet G (frontier (partitionSet R_int W_sup 0))
    rw [partitionSet_zero]; exact hWfr
  · change IsSmallSet G (frontier (partitionSet R_int W_sup 1))
    rw [partitionSet_one]; exact hWfr.frontier_compl_closure.frontier_inter hRfr
  · change IsSmallSet G (frontier (partitionSet R_int W_sup 2))
    rw [partitionSet_two]
    exact hWfr.frontier_compl_closure.frontier_inter hRfr.frontier_compl_closure

private lemma compl_iUnion_partitionSet_subset {X : Type*} [TopologicalSpace X]
    (R_int W_sup : Set X) :
    (⋃ j : Fin 3, partitionSet R_int W_sup j)ᶜ ⊆ frontier W_sup ∪ frontier R_int := by
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hx
  by_cases hxW : x ∈ closure W_sup
  · exact Or.inl ⟨hxW, fun hxint ↦ hx 0 (by rw [partitionSet_zero]; exact interior_subset hxint)⟩
  · refine Or.inr ?_
    by_cases hxR : x ∈ closure R_int
    · exact ⟨hxR, fun hxint ↦ hx 1 (by
        rw [partitionSet_one]; exact ⟨hxW, interior_subset hxint⟩)⟩
    · exact (hx 2 (by rw [partitionSet_two]; exact ⟨hxW, hxR⟩)).elim

private def goodShape {G : Type*} [DecidableEq G] (T : Finset G) (σ : ↥T → Fin 3) : Finset G :=
  (Finset.univ.filter fun t : ↥T ↦ σ t = 1 ∨ σ t = 2).image Subtype.val

private def goodCore {G : Type*} [DecidableEq G] (T : Finset G) (σ : ↥T → Fin 3) : Finset G :=
  (Finset.univ.filter fun t : ↥T ↦ σ t = 1).image Subtype.val

private noncomputable def goodSig {G : Type*} [DecidableEq G] (T : Finset G) (θ η₀ : ℝ) :
    Finset (↥T → Fin 3) := by
  classical
  exact Finset.univ.filter fun σ ↦
    (1 - θ) * (T.card : ℝ) ≤ ((goodShape T σ).card : ℝ) ∧
    (η₀ / 2) * (T.card : ℝ) ≤ ((goodCore T σ).card : ℝ)

private lemma goodShape_subset {G : Type*} [DecidableEq G] (T : Finset G) (σ : ↥T → Fin 3) :
    goodShape T σ ⊆ T := by
  intro s hs
  rcases Finset.mem_image.1 hs with ⟨t, _, rfl⟩
  exact t.2

private lemma goodCore_subset_goodShape {G : Type*} [DecidableEq G] (T : Finset G)
    (σ : ↥T → Fin 3) :
    goodCore T σ ⊆ goodShape T σ := by
  intro s hs
  rcases Finset.mem_image.1 hs with ⟨t, ht, rfl⟩
  exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl
    (Finset.mem_filter.1 ht).2⟩, rfl⟩

private lemma goodShape_card_ge {G : Type*} [DecidableEq G] {T : Finset G} {θ η₀ : ℝ}
    {σ : ↥T → Fin 3} (hσ : σ ∈ goodSig T θ η₀) :
    (1 - θ) * (T.card : ℝ) ≤ ((goodShape T σ).card : ℝ) := by
  classical
  dsimp [goodSig] at hσ
  exact (Finset.mem_filter.1 hσ).2.1

private lemma goodCore_card_ge {G : Type*} [DecidableEq G] {T : Finset G} {θ η₀ : ℝ}
    {σ : ↥T → Fin 3} (hσ : σ ∈ goodSig T θ η₀) :
    (η₀ / 2) * (T.card : ℝ) ≤ ((goodCore T σ).card : ℝ) := by
  classical
  dsimp [goodSig] at hσ
  exact (Finset.mem_filter.1 hσ).2.2

private def layerBase {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (D_n R_int W_sup : Set X) (T : Finset G) (σ : ↥T → Fin 3) : Set X :=
  D_n ∩ ⋂ t : ↥T, (t.1)⁻¹ • partitionSet R_int W_sup (σ t)

private noncomputable def overwriteLayer {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {D_n R_int W_sup : Set X} (hDo : IsOpen D_n) (hDsmall : IsSmallSet G (frontier D_n))
    (hDdisj : (T : Set G).PairwiseDisjoint (fun t ↦ t • D_n))
    (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int))
    (hWo : IsOpen W_sup) (hWfr : IsSmallSet G (frontier W_sup)) :
    OpenSmallBoundaryCastle G X K₁ ε₁ :=
  let good := goodSig T θ η₀
  let e := (goodSig T θ η₀).equivFin
  { numTowers := good.card
    shape := fun i ↦ goodShape T (e.symm i).1
    base := fun i ↦ layerBase D_n R_int W_sup T (e.symm i).1
    isFolnerInvariant := fun i ↦
      hstab hT_K₁ (goodShape_subset T _) (goodShape_card_ge (e.symm i).2)
    isOpen_base := fun i ↦
      hDo.inter (isOpen_iInter_of_finite fun t ↦ (isOpen_partitionSet hRo hWo _).smul _)
    isSmallSet_frontier_base := fun i ↦ by
      have hfr_sub : frontier (layerBase D_n R_int W_sup T (e.symm i).1) ⊆
          frontier D_n ∪ ⋃ t ∈ (Finset.univ : Finset ↥T),
            frontier ((t.1)⁻¹ • partitionSet R_int W_sup ((e.symm i).1 t)) := by
        intro x hx
        rcases frontier_inter_subset _ _ hx with h | h
        · exact Or.inl h.1
        · refine Or.inr ?_
          have hfi : frontier (⋂ t : ↥T, (t.1)⁻¹ • partitionSet R_int W_sup ((e.symm i).1 t)) ⊆
              ⋃ t ∈ (Finset.univ : Finset ↥T),
                frontier ((t.1)⁻¹ • partitionSet R_int W_sup ((e.symm i).1 t)) := by
            have hcompl :
                (⋂ t : ↥T, (t.1)⁻¹ • partitionSet R_int W_sup ((e.symm i).1 t))ᶜ =
                  ⋃ t ∈ (Finset.univ : Finset ↥T),
                    ((t.1)⁻¹ • partitionSet R_int W_sup ((e.symm i).1 t))ᶜ := by
              ext y; simp
            rw [← frontier_compl, hcompl]
            refine (frontier_finset_biUnion_subset _ _).trans ?_
            refine Set.iUnion₂_mono fun t _ ↦ ?_
            rw [frontier_compl]
          exact hfi h.2
      refine IsSmallSet.mono hfr_sub (hDsmall.union ?_)
      refine IsSmallSet.biUnion_finset (G := G) Finset.univ fun t _ ↦ ?_
      exact (isSmallSet_frontier_partitionSet hRfr hWfr _).frontier_smul _
    pairwiseDisjoint := fun i₁ i₂ s₁ s₂ hs₁ hs₂ hne ↦ by
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      rcases hz₁ with ⟨x₁, hx₁, rfl⟩
      rcases hz₂ with ⟨x₂, hx₂, heq⟩
      have hs₁T : s₁ ∈ (T : Set G) := goodShape_subset T _ hs₁
      have hs₂T : s₂ ∈ (T : Set G) := goodShape_subset T _ hs₂
      have hseq : s₁ = s₂ := by
        by_contra hs_ne
        exact Set.disjoint_left.1 (hDdisj hs₁T hs₂T hs_ne) ⟨x₁, hx₁.1, rfl⟩ ⟨x₂, hx₂.1, heq⟩
      subst hseq
      have hxeq : x₁ = x₂ := smul_left_cancel s₁ heq.symm
      subst hxeq
      have hσ_ne : e.symm i₁ ≠ e.symm i₂ := fun h ↦ hne (Prod.ext (e.symm.injective h) rfl)
      have hfun_ne : (e.symm i₁).1 ≠ (e.symm i₂).1 := fun h ↦ hσ_ne (Subtype.ext h)
      obtain ⟨t, ht⟩ := Function.ne_iff.1 hfun_ne
      rcases Set.mem_iInter.1 hx₁.2 t with ⟨y₁, hy₁, hty₁⟩
      rcases Set.mem_iInter.1 hx₂.2 t with ⟨y₂, hy₂, hty₂⟩
      have hy₁' : t.1 • x₁ ∈ partitionSet R_int W_sup ((e.symm i₁).1 t) := by
        simpa [← hty₁] using hy₁
      have hy₂' : t.1 • x₁ ∈ partitionSet R_int W_sup ((e.symm i₂).1 t) := by
        simpa [← hty₂] using hy₂
      exact Set.disjoint_left.1 (pairwise_disjoint_partitionSet R_int W_sup ht) hy₁' hy₂' }

private lemma overwriteLayer_disjoint_prev {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {D_n R_int : Set X} (hDo : IsOpen D_n) (hDsmall : IsSmallSet G (frontier D_n))
    (hDdisj : (T : Set G).PairwiseDisjoint (fun t ↦ t • D_n))
    (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int))
    (W_prev : OpenSmallBoundaryCastle G X K₁ ε₁) :
    ∀ ⦃i₁ : Fin W_prev.numTowers⦄ ⦃s₁ : G⦄
      ⦃i₂ : Fin (overwriteLayer η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr
        W_prev.isOpen_support W_prev.isSmallSet_frontier_support).numTowers⦄ ⦃s₂ : G⦄,
      s₁ ∈ W_prev.shape i₁ →
      s₂ ∈ (overwriteLayer η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr
        W_prev.isOpen_support W_prev.isSmallSet_frontier_support).shape i₂ →
      Disjoint (s₁ • W_prev.base i₁)
        (s₂ • (overwriteLayer η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr
          W_prev.isOpen_support W_prev.isSmallSet_frontier_support).base i₂) := by
  intro i₁ s₁ i₂ s₂ hs₁ hs₂
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases hz₂ with ⟨x, hx, rfl⟩
  let e := (goodSig T θ η₀).equivFin
  have hs₂_mem : s₂ ∈ goodShape T (e.symm i₂).1 := hs₂
  have hs₂T : s₂ ∈ T := goodShape_subset T _ hs₂_mem
  have hst := Set.mem_iInter.1 hx.2 ⟨s₂, hs₂T⟩
  rcases hst with ⟨y, hy, hsy⟩
  have hzy : s₂ • x ∈ partitionSet R_int W_prev.support ((e.symm i₂).1 ⟨s₂, hs₂T⟩) := by
    simpa [← hsy] using hy
  dsimp [goodShape] at hs₂_mem
  rcases Finset.mem_image.1 hs₂_mem with ⟨t, ht, hts⟩
  have ht_eq : t = ⟨s₂, hs₂T⟩ := Subtype.ext hts
  subst ht_eq
  have hz_supp : s₂ • x ∈ W_prev.support := W_prev.mem_support_iff.2 ⟨i₁, s₁, hs₁, hz₁⟩
  rcases (Finset.mem_filter.1 ht).2 with h1 | h2
  · rw [h1, partitionSet_one] at hzy
    exact hzy.1 (subset_closure hz_supp)
  · rw [h2, partitionSet_two] at hzy
    exact hzy.1 (subset_closure hz_supp)

private noncomputable def overwriteCastle {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {M : ℕ} {D : Fin M → Set X} (hDo : ∀ n, IsOpen (D n))
    (hDsmall : ∀ n, IsSmallSet G (frontier (D n)))
    (hDdisj : ∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • D n))
    {R_int : Set X} (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int)) :
    ℕ → OpenSmallBoundaryCastle G X K₁ ε₁ :=
  Nat.rec (emptyOpenCastle G X K₁ ε₁) fun k prev ↦
    if hk : k < M then
      let n : Fin M := ⟨k, hk⟩
      appendOpenCastles prev
        (overwriteLayer η₀ hT_K₁ hstab (hDo n) (hDsmall n) (hDdisj n) hRo hRfr
          prev.isOpen_support prev.isSmallSet_frontier_support)
        (overwriteLayer_disjoint_prev η₀ hT_K₁ hstab (hDo n) (hDsmall n) (hDdisj n) hRo hRfr prev)
    else prev

private lemma overwriteCastle_zero {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {M : ℕ} {D : Fin M → Set X} (hDo : ∀ n, IsOpen (D n))
    (hDsmall : ∀ n, IsSmallSet G (frontier (D n)))
    (hDdisj : ∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • D n))
    {R_int : Set X} (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int)) :
    overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr 0 =
      emptyOpenCastle G X K₁ ε₁ := rfl

private lemma overwriteCastle_succ {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {M : ℕ} {D : Fin M → Set X} (hDo : ∀ n, IsOpen (D n))
    (hDsmall : ∀ n, IsSmallSet G (frontier (D n)))
    (hDdisj : ∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • D n))
    {R_int : Set X} (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int))
    {k : ℕ} (hk : k < M) :
    overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr (k + 1) =
      appendOpenCastles (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr k)
        (overwriteLayer η₀ hT_K₁ hstab (hDo ⟨k, hk⟩) (hDsmall ⟨k, hk⟩) (hDdisj ⟨k, hk⟩) hRo hRfr
          (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr k).isOpen_support
          (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo
            hRfr k).isSmallSet_frontier_support)
        (overwriteLayer_disjoint_prev η₀ hT_K₁ hstab (hDo ⟨k, hk⟩) (hDsmall ⟨k, hk⟩)
          (hDdisj ⟨k, hk⟩) hRo hRfr _) :=
  dite_eq_left hk

private lemma overwriteLayer_support {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {D_n R_int W_sup : Set X} (hDo : IsOpen D_n) (hDsmall : IsSmallSet G (frontier D_n))
    (hDdisj : (T : Set G).PairwiseDisjoint (fun t ↦ t • D_n))
    (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int))
    (hWo : IsOpen W_sup) (hWfr : IsSmallSet G (frontier W_sup)) :
    (overwriteLayer η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr hWo hWfr).support =
      ⋃ σ ∈ goodSig T θ η₀, ⋃ s ∈ goodShape T σ, s • layerBase D_n R_int W_sup T σ := by
  ext x
  simp only [OpenSmallBoundaryCastle.mem_support_iff, overwriteLayer, Set.mem_iUnion, exists_prop]
  let e := (goodSig T θ η₀).equivFin
  constructor
  · rintro ⟨i, s, hs, hx⟩
    exact ⟨(e.symm i).1, (e.symm i).2, s, hs, hx⟩
  · rintro ⟨σ, hσ, s, hs, hx⟩
    exact ⟨e ⟨σ, hσ⟩, s, by simpa [e] using hs, by simpa [e] using hx⟩

private lemma overwriteCastle_support {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {M : ℕ} {D : Fin M → Set X} (hDo : ∀ n, IsOpen (D n))
    (hDsmall : ∀ n, IsSmallSet G (frontier (D n)))
    (hDdisj : ∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • D n))
    {R_int : Set X} (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int))
    {k : ℕ} (hk : k ≤ M) :
    (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr k).support =
      ⋃ n : Fin M, if n.1 < k then
        ⋃ σ ∈ goodSig T θ η₀, ⋃ s ∈ goodShape T σ,
          s • layerBase (D n) R_int
            (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr n.1).support T σ
      else ∅ := by
  induction k with
  | zero =>
      rw [overwriteCastle_zero, emptyOpenCastle_support]
      simp
  | succ k ih =>
      have hk_lt : k < M := hk
      have ih' := ih hk_lt.le
      rw [overwriteCastle_succ η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr hk_lt,
        appendOpenCastles_support, overwriteLayer_support η₀]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ite_empty_right, exists_prop]
      constructor
      · rintro (hx | ⟨σ, hσ, s, hs, hx⟩)
        · rw [ih'] at hx
          simp only [Set.mem_iUnion, Set.mem_ite_empty_right, exists_prop] at hx
          rcases hx with ⟨n, hnk, hx⟩
          exact ⟨n, Nat.lt_succ_of_lt hnk, hx⟩
        · exact ⟨⟨k, hk_lt⟩, Nat.lt_succ_self k, σ, hσ, s, hs, hx⟩
      · rintro ⟨n, hnk, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hnk with hlt | heq
        · refine Or.inl ?_
          rw [ih']
          simp only [Set.mem_iUnion, Set.mem_ite_empty_right, exists_prop]
          exact ⟨n, hlt, hx⟩
        · have hn_eq : n = ⟨k, hk_lt⟩ := Fin.ext heq
          subst hn_eq
          exact Or.inr hx

private lemma overwriteCastle_support_mono {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {M : ℕ} {D : Fin M → Set X} (hDo : ∀ n, IsOpen (D n))
    (hDsmall : ∀ n, IsSmallSet G (frontier (D n)))
    (hDdisj : ∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • D n))
    {R_int : Set X} (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int))
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2M : k₂ ≤ M) :
    (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr k₁).support ⊆
      (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr k₂).support := by
  intro x hx
  rw [overwriteCastle_support η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr (h12.trans h2M)] at hx
  rw [overwriteCastle_support η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr h2M]
  simp only [Set.mem_iUnion, Set.mem_ite_empty_right] at hx ⊢
  rcases hx with ⟨n, hnk₁, hn⟩
  exact ⟨n, lt_of_lt_of_le hnk₁ h12, hn⟩

private lemma mem_W_of_mem_layerBase {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {M : ℕ} {D : Fin M → Set X} (hDo : ∀ n, IsOpen (D n))
    (hDsmall : ∀ n, IsSmallSet G (frontier (D n)))
    (hDdisj : ∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • D n))
    {R_int : Set X} (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int))
    {n : Fin M} {σ : ↥T → Fin 3} (hσ : σ ∈ goodSig T θ η₀) {y : X}
    (hy : y ∈ layerBase (D n) R_int
      (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr n.1).support T σ)
    {t : G} (ht : t ∈ T) :
    t • y ∈ (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr M).support := by
  by_cases h12 : σ ⟨t, ht⟩ = 1 ∨ σ ⟨t, ht⟩ = 2
  · have ht_shape : t ∈ goodShape T σ :=
      Finset.mem_image.2 ⟨⟨t, ht⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h12⟩, rfl⟩
    have hmem : t • y ∈ (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr
        (n.1 + 1)).support := by
      rw [overwriteCastle_support η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr n.2]
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      simp only [Set.mem_ite_empty_right, Nat.lt_succ_self n.1, true_and, Set.mem_iUnion,
        exists_prop]
      exact ⟨σ, hσ, t, ht_shape, Set.smul_mem_smul_set hy⟩
    exact overwriteCastle_support_mono η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr n.2 le_rfl hmem
  · have h0 : σ ⟨t, ht⟩ = 0 := by
      have hv := (σ ⟨t, ht⟩).isLt
      omega
    have hy_t := Set.mem_iInter.1 hy.2 ⟨t, ht⟩
    rcases hy_t with ⟨w, hw, htw⟩
    have hty : t • y ∈ partitionSet R_int
        (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr n.1).support
        (σ ⟨t, ht⟩) := by
      simpa [← htw] using hw
    rw [h0, partitionSet_zero] at hty
    exact overwriteCastle_support_mono η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr
      (Nat.le_of_lt n.2) le_rfl hty

private lemma overwriteLayer_measure {G X : Type*} [Group G] [DecidableEq G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {D_n R_int W_sup R : Set X} (hDo : IsOpen D_n) (hDsmall : IsSmallSet G (frontier D_n))
    (hDdisj : (T : Set G).PairwiseDisjoint (fun t ↦ t • D_n))
    (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int)) (hR_sub : R_int ⊆ R)
    (hWo : IsOpen W_sup) (hWfr : IsSmallSet G (frontier W_sup))
    {μ : Measure X} (hinv : SMulInvariantMeasure G X μ) :
    let L := overwriteLayer η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr hWo hWfr
    μ L.support = ∑ σ ∈ goodSig T θ η₀, ((goodShape T σ).card : ℝ≥0∞) *
        μ (layerBase D_n R_int W_sup T σ) ∧
      ∑ σ ∈ goodSig T θ η₀, ((goodCore T σ).card : ℝ≥0∞) *
        μ (layerBase D_n R_int W_sup T σ) ≤ μ (L.support ∩ R) := by
  intro L
  let good := goodSig T θ η₀
  let e := good.equivFin
  let P : Finset ((i : Fin L.numTowers) × G) := Finset.univ.sigma L.shape
  have hL_eq : L.support = ⋃ p ∈ P, p.2 • L.base p.1 := by
    ext x
    simp only [OpenSmallBoundaryCastle.mem_support_iff, Set.mem_iUnion, exists_prop, P,
      Finset.mem_sigma, Finset.mem_univ, true_and, Sigma.exists]
  have hP_disj : (P : Set ((i : Fin L.numTowers) × G)).PairwiseDisjoint
      (fun p ↦ p.2 • L.base p.1) := by
    rintro ⟨i₁, s₁⟩ hp₁ ⟨i₂, s₂⟩ hp₂ hne
    have hs₁ : s₁ ∈ L.shape i₁ := (Finset.mem_sigma.1 hp₁).2
    have hs₂ : s₂ ∈ L.shape i₂ := (Finset.mem_sigma.1 hp₂).2
    refine L.pairwiseDisjoint hs₁ hs₂ ?_
    intro heq
    apply hne
    rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩
    rfl
  have hP_meas : ∀ p ∈ P, MeasurableSet (p.2 • L.base p.1) := fun p _ ↦
    ((L.isOpen_base p.1).smul p.2).measurableSet
  have hμ_supp : μ L.support =
      ∑ σ ∈ good, ((goodShape T σ).card : ℝ≥0∞) * μ (layerBase D_n R_int W_sup T σ) := by
    rw [hL_eq, MeasureTheory.measure_biUnion_finset hP_disj hP_meas]
    simp_rw [MeasureTheory.measure_smul]
    dsimp [P]
    rw [Finset.sum_sigma]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_coe_sort good]
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ rfl
  let Q : Finset ((i : Fin L.numTowers) × G) :=
    Finset.univ.sigma (fun i ↦ goodCore T (e.symm i).1)
  have hQ_sub : (⋃ p ∈ Q, p.2 • L.base p.1) ⊆ L.support ∩ R := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop, Q, Finset.mem_sigma, Finset.mem_univ, true_and,
      Sigma.exists] at hx
    rcases hx with ⟨i, s, hs, hx⟩
    have hs_shape : s ∈ L.shape i := goodCore_subset_goodShape T _ hs
    refine ⟨L.mem_support_iff.2 ⟨i, s, hs_shape, hx⟩, hR_sub ?_⟩
    rcases hx with ⟨y, hy, rfl⟩
    dsimp [goodCore] at hs
    rcases Finset.mem_image.1 hs with ⟨t, ht, hts⟩
    have hsT : s ∈ T := goodShape_subset T _ (goodCore_subset_goodShape T _ hs)
    have ht_eq : t = ⟨s, hsT⟩ := Subtype.ext hts
    subst ht_eq
    have hy_i := Set.mem_iInter.1 hy.2 ⟨s, hsT⟩
    rcases hy_i with ⟨w, hw, hsw⟩
    have hsw' : s • y ∈ partitionSet R_int W_sup ((e.symm i).1 ⟨s, hsT⟩) := by
      simpa [← hsw] using hw
    rw [(Finset.mem_filter.1 ht).2, partitionSet_one] at hsw'
    exact hsw'.2
  have hQ_disj : (Q : Set ((i : Fin L.numTowers) × G)).PairwiseDisjoint
      (fun p ↦ p.2 • L.base p.1) := by
    refine hP_disj.subset ?_
    rintro ⟨i, s⟩ hp
    rw [Finset.coe_sigma, Set.mem_sigma_iff] at hp
    rw [Finset.coe_sigma, Set.mem_sigma_iff]
    exact ⟨Finset.mem_univ _, goodCore_subset_goodShape T _ hp.2⟩
  have hQ_meas : ∀ p ∈ Q, MeasurableSet (p.2 • L.base p.1) := fun p _ ↦
    ((L.isOpen_base p.1).smul p.2).measurableSet
  have hμ_inter : ∑ σ ∈ good, ((goodCore T σ).card : ℝ≥0∞) *
      μ (layerBase D_n R_int W_sup T σ) ≤ μ (L.support ∩ R) := by
    calc
      ∑ σ ∈ good, ((goodCore T σ).card : ℝ≥0∞) * μ (layerBase D_n R_int W_sup T σ)
          = ∑ i : Fin L.numTowers, ((goodCore T (e.symm i).1).card : ℝ≥0∞) * μ (L.base i) := by
            rw [← Finset.sum_coe_sort good]
            exact (Fintype.sum_equiv e.symm _ _ fun i ↦ rfl).symm
      _ = ∑ p ∈ Q, μ (p.2 • L.base p.1) := by
            simp_rw [MeasureTheory.measure_smul]
            dsimp [Q]
            rw [Finset.sum_sigma]
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ = μ (⋃ p ∈ Q, p.2 • L.base p.1) :=
            (MeasureTheory.measure_biUnion_finset hQ_disj hQ_meas).symm
      _ ≤ μ (L.support ∩ R) := measure_mono hQ_sub
  exact ⟨hμ_supp, hμ_inter⟩

private lemma overwriteCastle_measure_bounds {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {K₁ : Finset G} {ε₁ θ : ℝ} (η₀ : ℝ) {T : Finset G}
    (hT_K₁ : Group.IsFolnerInvariant K₁ θ T)
    (hstab : ∀ {T' S' : Finset G}, Group.IsFolnerInvariant K₁ θ T' → S' ⊆ T' →
      (1 - θ) * (T'.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S')
    {M : ℕ} {D : Fin M → Set X} (hDo : ∀ n, IsOpen (D n))
    (hDsmall : ∀ n, IsSmallSet G (frontier (D n)))
    (hDdisj : ∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • D n))
    {R_int R : Set X} (hRo : IsOpen R_int) (hRfr : IsSmallSet G (frontier R_int))
    (hR_sub : R_int ⊆ R) (hR_meas : MeasurableSet R) (hθ_lt : θ < 1 / 2) (hη₀_pos : 0 < η₀)
    {μ : Measure X} (hinv : SMulInvariantMeasure G X μ) {k : ℕ} (hk : k ≤ M) :
    let W_k := (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr k).support
    let baseSum := ∑ n ∈ Finset.univ.filter (fun n : Fin M ↦ n.1 < k),
      ∑ σ ∈ goodSig T θ η₀, μ (layerBase (D n) R_int
        (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr n.1).support T σ)
    μ W_k ≤ (T.card : ℝ≥0∞) * baseSum ∧
      ENNReal.ofReal (1 / 2) * (T.card : ℝ≥0∞) * baseSum ≤ μ W_k ∧
      ENNReal.ofReal (η₀ / 2) * (T.card : ℝ≥0∞) * baseSum ≤ μ (W_k ∩ R) := by
  classical
  induction k with
  | zero =>
      simp [overwriteCastle_zero]
  | succ k ih =>
      have hk_lt : k < M := hk
      obtain ⟨ih_le, ih_low, ih_inter⟩ := ih hk_lt.le
      let W_prev := overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr k
      let n : Fin M := ⟨k, hk_lt⟩
      let L := overwriteLayer η₀ hT_K₁ hstab (hDo n) (hDsmall n) (hDdisj n) hRo hRfr
        W_prev.isOpen_support W_prev.isSmallSet_frontier_support
      let baseSumPrev := ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < k),
        ∑ σ ∈ goodSig T θ η₀, μ (layerBase (D m) R_int
          (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr m.1).support T σ)
      let L_base := ∑ σ ∈ goodSig T θ η₀, μ (layerBase (D n) R_int W_prev.support T σ)
      have hfilter : Finset.univ.filter (fun m : Fin M ↦ m.1 < k + 1) =
          insert n (Finset.univ.filter (fun m : Fin M ↦ m.1 < k)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, n]
        omega
      have hn_not : n ∉ Finset.univ.filter (fun m : Fin M ↦ m.1 < k) := by
        simp [n]
      have hbase_eq : (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < k + 1),
          ∑ σ ∈ goodSig T θ η₀, μ (layerBase (D m) R_int
            (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr m.1).support T σ)) =
          baseSumPrev + L_base := by
        rw [hfilter, Finset.sum_insert hn_not, add_comm]
      have hW_succ : (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr
          (k + 1)).support = W_prev.support ∪ L.support := by
        rw [overwriteCastle_succ η₀ hT_K₁ hstab hDo hDsmall hDdisj hRo hRfr hk_lt,
          appendOpenCastles_support]
      have hdisj : Disjoint W_prev.support L.support :=
        appendOpenCastles_disjoint_support
          (overwriteLayer_disjoint_prev η₀ hT_K₁ hstab (hDo n) (hDsmall n) (hDdisj n) hRo hRfr
            W_prev)
      have hμ_add : μ (W_prev.support ∪ L.support) = μ W_prev.support + μ L.support :=
        measure_union hdisj L.isOpen_support.measurableSet
      have hdisj_inter : Disjoint (W_prev.support ∩ R) (L.support ∩ R) :=
        hdisj.mono Set.inter_subset_left Set.inter_subset_left
      have hμ_inter_add : μ ((W_prev.support ∪ L.support) ∩ R) =
          μ (W_prev.support ∩ R) + μ (L.support ∩ R) := by
        rw [Set.union_inter_distrib_right]
        exact measure_union hdisj_inter (L.isOpen_support.measurableSet.inter hR_meas)
      obtain ⟨hL_eq, hL_inter⟩ := overwriteLayer_measure η₀ hT_K₁ hstab (hDo n) (hDsmall n)
        (hDdisj n) hRo hRfr hR_sub W_prev.isOpen_support W_prev.isSmallSet_frontier_support hinv
      have hL_le : μ L.support ≤ (T.card : ℝ≥0∞) * L_base := by
        rw [hL_eq]
        calc
          ∑ σ ∈ goodSig T θ η₀, ((goodShape T σ).card : ℝ≥0∞) *
              μ (layerBase (D n) R_int W_prev.support T σ)
              ≤ ∑ σ ∈ goodSig T θ η₀, (T.card : ℝ≥0∞) *
                  μ (layerBase (D n) R_int W_prev.support T σ) := by
                refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right ?_ bot_le
                exact Nat.cast_le.2 (Finset.card_le_card (goodShape_subset T σ))
          _ = (T.card : ℝ≥0∞) * L_base := by rw [← Finset.mul_sum]
      have hL_low : ENNReal.ofReal (1 / 2) * (T.card : ℝ≥0∞) * L_base ≤ μ L.support := by
        rw [hL_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_right ?_ bot_le
        rw [← ENNReal.ofReal_natCast T.card, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_natCast (goodShape T σ).card]
        exact ENNReal.ofReal_le_ofReal (by
          have h1 := goodShape_card_ge hσ
          have h2 : (1 / 2 : ℝ) ≤ 1 - θ := by linarith
          nlinarith [show (0 : ℝ) ≤ (T.card : ℝ) by positivity])
      have hL_inter_low :
          ENNReal.ofReal (η₀ / 2) * (T.card : ℝ≥0∞) * L_base ≤ μ (L.support ∩ R) := by
        refine le_trans ?_ hL_inter
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_right ?_ bot_le
        rw [← ENNReal.ofReal_natCast T.card, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_natCast (goodCore T σ).card]
        exact ENNReal.ofReal_le_ofReal (goodCore_card_ge hσ)
      refine ⟨?_, ?_, ?_⟩
      · rw [hW_succ, hμ_add, hbase_eq, mul_add]
        exact add_le_add ih_le hL_le
      · rw [hW_succ, hμ_add, hbase_eq, mul_add]
        exact add_le_add ih_low hL_low
      · rw [hW_succ, hμ_inter_add, hbase_eq, mul_add]
        exact add_le_add ih_inter hL_inter_low

private lemma lintegral_finset_sum_indicator_one {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (A : ι → Set α) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∫⁻ x, ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ) = ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_meas : MeasurableSet (A a) := hA a (Finset.mem_insert_self a s)
      rw [lintegral_add_left (measurable_const.indicator ha_meas)]
      rw [show (fun x ↦ (A a).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = (A a).indicator 1 from rfl,
        lintegral_indicator_one ha_meas, ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))]

/-- **Topological castle overwrite step**: given an open `(K₁, ε₁)`-invariant small-boundary
castle `C` with support `V` and remainder `R = Vᶜ`, and `θ ∈ (0, 1/2)` satisfying Kerr–Szabó
subset stability for `(K₁, ε₁)`, there exists an open `(K₁, ε₁)`-invariant small-boundary castle
`C'` with support `V'` such that for every `G`-invariant Borel probability measure `μ`:
1. `(μ V').toReal ≥ (μ V).toReal - θ * η₀^2 / 32`, and
2. if `(μ R).toReal ≥ η₀`, then `(μ V').toReal ≥ (μ V).toReal + θ * η₀^2 / 16`. -/
theorem exists_openSmallBoundaryCastle_step {G X : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hsbp : HasSmallBoundaryProperty G X) {K₁ : Finset G} (h1K₁ : (1 : G) ∈ K₁)
    {ε₁ η₀ θ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / 2)
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2)
    (hstab : ∀ {T S : Finset G}, Group.IsFolnerInvariant K₁ θ T → S ⊆ T →
      (1 - θ) * (T.card : ℝ) ≤ (S.card : ℝ) → Group.IsFolnerInvariant K₁ ε₁ S)
    (C : OpenSmallBoundaryCastle G X K₁ ε₁) :
    ∃ C' : OpenSmallBoundaryCastle G X K₁ ε₁,
      ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
        (μ C.support).toReal - θ * η₀ ^ 2 / 32 ≤ (μ C'.support).toReal ∧
        (η₀ ≤ (μ C.supportᶜ).toReal →
          (μ C.support).toReal + θ * η₀ ^ 2 / 16 ≤ (μ C'.support).toReal) := by
  classical
  let V : Set X := C.support
  let R : Set X := Vᶜ
  let R_int : Set X := interior R
  have hV_open : IsOpen V := C.isOpen_support
  have hV_fr : IsSmallSet G (frontier V) := C.isSmallSet_frontier_support
  have hR_closed : IsClosed R := hV_open.isClosed_compl
  have hR_int_open : IsOpen R_int := isOpen_interior
  have hR_int_sub : R_int ⊆ R := interior_subset
  have hR_sdiff_small : IsSmallSet G (R \ R_int) := by
    have heq : R \ R_int = frontier V := by
      rw [← frontier_compl V]
      exact congrArg (· \ interior R) hR_closed.closure_eq.symm
    simpa [heq] using hV_fr
  have hR_int_fr : IsSmallSet G (frontier R_int) := by
    rw [← frontier_compl V] at hV_fr
    exact hV_fr.frontier_interior
  let K_old : Finset G := insert 1 (Finset.univ.biUnion C.shape)
  let H₀ : Finset G := K_old * K_old⁻¹
  have hH₀_inv : ∀ h ∈ H₀, h⁻¹ ∈ H₀ := by
    intro h hh
    rcases Finset.mem_mul.1 hh with ⟨a, ha, b', hb', rfl⟩
    rcases Finset.mem_inv.1 hb' with ⟨b, hb, rfl⟩
    exact Finset.mem_mul.2 ⟨b, hb, a⁻¹, Finset.mem_inv.2 ⟨a, ha, rfl⟩, by simp⟩
  let α : ℝ := min θ (θ * η₀ ^ 2 / (64 * ((H₀.card : ℝ) + 1)))
  have hα_pos : 0 < α := lt_min hθ_pos (by positivity)
  obtain ⟨T, hT⟩ := Group.Amenable.exists_isFolnerInvariant (K₁ ∪ H₀) hα_pos
  have hT_K₁ : Group.IsFolnerInvariant K₁ θ T :=
    (hT.of_subset Finset.subset_union_left).mono_eps (min_le_left _ _)
  have hT_ne : T.Nonempty := hT.nonempty
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hT_ne.card_pos
  have hT_sdiff : ∀ h ∈ H₀, ((T \ (h⁻¹ • T)).card : ℝ) < α * (T.card : ℝ) := fun h hh ↦ by
    have h1_mem : (1 : G) ∈ K₁ ∪ H₀ := Finset.mem_union_left _ h1K₁
    have hinv_mem : h⁻¹ ∈ K₁ ∪ H₀ := Finset.mem_union_right _ (hH₀_inv h hh)
    have hnc := hT.ncard_sdiff_lt h1_mem hinv_mem
    have heq : ((T : Set G) \ (h⁻¹ • (T : Set G))) = ↑(T \ (h⁻¹ • T)) := by
      ext g
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_smul_set, Finset.mem_sdiff,
        Finset.mem_smul_finset, smul_eq_mul]
    rwa [heq, Set.ncard_coe_finset] at hnc
  obtain ⟨M, D, hDo, hDcov, hDsmall, hDdisj⟩ :=
    exists_isOpen_cover_isSmallSet_frontier_pairwiseDisjoint hfree hsbp T
  let W_castle := overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open hR_int_fr M
  let W : Set X := W_castle.support
  have hW_open : IsOpen W := W_castle.isOpen_support
  have hW_fr : IsSmallSet G (frontier W) := W_castle.isSmallSet_frontier_support
  let trimmedBase : Fin C.numTowers → Set X := fun i ↦
    C.base i \ ⋃ s ∈ C.shape i, s⁻¹ • closure W
  let C_trim : OpenSmallBoundaryCastle G X K₁ ε₁ :=
    { numTowers := C.numTowers
      shape := C.shape
      base := trimmedBase
      isFolnerInvariant := C.isFolnerInvariant
      isOpen_base := fun i ↦ by
        refine (C.isOpen_base i).sdiff ?_
        exact (C.shape i).finite_toSet.isClosed_biUnion fun s _ ↦
          (Homeomorph.smul s⁻¹ : X ≃ₜ X).isClosedMap _ isClosed_closure
      isSmallSet_frontier_base := fun i ↦ by
        let B := ⋃ s ∈ C.shape i, s⁻¹ • closure W
        have hfr_sub : frontier (trimmedBase i) ⊆
            frontier (C.base i) ∪ ⋃ s ∈ C.shape i, frontier (s⁻¹ • closure W) := by
          intro x hx
          rcases frontier_inter_subset (C.base i) Bᶜ hx with h | h
          · exact Or.inl h.1
          · refine Or.inr ?_
            rw [frontier_compl] at h
            exact frontier_finset_biUnion_subset (C.shape i) _ h.2
        refine IsSmallSet.mono hfr_sub ((C.isSmallSet_frontier_base i).union ?_)
        refine IsSmallSet.biUnion_finset (G := G) (C.shape i) fun s _ ↦ ?_
        exact hW_fr.frontier_closure.frontier_smul s⁻¹
      pairwiseDisjoint := fun i₁ i₂ s₁ s₂ hs₁ hs₂ hne ↦
        (C.pairwiseDisjoint hs₁ hs₂ hne).mono (Set.smul_set_mono Set.sdiff_subset)
          (Set.smul_set_mono Set.sdiff_subset) }
  have hdisj_trim : ∀ ⦃i₁ : Fin C_trim.numTowers⦄ ⦃s₁ : G⦄
      ⦃i₂ : Fin W_castle.numTowers⦄ ⦃s₂ : G⦄,
      s₁ ∈ C_trim.shape i₁ → s₂ ∈ W_castle.shape i₂ →
      Disjoint (s₁ • C_trim.base i₁) (s₂ • W_castle.base i₂) := by
    intro i₁ s₁ i₂ s₂ hs₁ hs₂
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ hzW
    apply hx.2
    refine Set.mem_iUnion₂.2 ⟨s₁, hs₁, ?_⟩
    exact ⟨s₁ • x, subset_closure (W_castle.mem_support_iff.2 ⟨i₂, s₂, hs₂, hzW⟩), by simp⟩
  let C' : OpenSmallBoundaryCastle G X K₁ ε₁ := appendOpenCastles C_trim W_castle hdisj_trim
  have hC'_supp : C'.support = C_trim.support ∪ W := appendOpenCastles_support _ _ hdisj_trim
  have hW_sub_C' : W ⊆ C'.support := by
    intro x hx; rw [hC'_supp]; exact Or.inr hx
  have h_trim_sub_V : C_trim.support ⊆ V := by
    rintro x hx
    rw [C_trim.mem_support_iff] at hx
    rcases hx with ⟨i, s, hs, ⟨y, hy, rfl⟩⟩
    exact C.mem_support_iff.2 ⟨i, s, hs, ⟨y, hy.1, rfl⟩⟩
  refine ⟨C', fun μ hprob hinv ↦ ?_⟩
  have h_small_meas : ∀ {E : Set X}, IsSmallSet G E → MeasurableSet E → μ E = 0 := by
    intro E hE hEm
    have hle := MulAction.measure_toReal_le_upperBanachDensity (G := G) μ hEm
    rw [← orbitCapacity_def, hE] at hle
    have h0 : (μ E).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top μ E)
  let baseSum : ℝ≥0∞ := ∑ n ∈ Finset.univ.filter (fun n : Fin M ↦ n.1 < M),
    ∑ σ ∈ goodSig T θ η₀, μ (layerBase (D n) R_int
      (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open hR_int_fr n.1).support T σ)
  obtain ⟨hW_le, hW_low, hW_inter_low⟩ := overwriteCastle_measure_bounds η₀ hT_K₁ hstab hDo
    hDsmall hDdisj hR_int_open hR_int_fr hR_int_sub hR_closed.measurableSet hθ_lt hη₀_pos hinv
    le_rfl
  have hbase_ne_top : baseSum ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top μ _
  have h_baseSum_bound : (T.card : ℝ) * baseSum.toReal ≤ 2 * (μ W).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ W) hW_low
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_natCast] at h1
    linarith
  have hW_le_real : (μ W).toReal ≤ (T.card : ℝ) * baseSum.toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hbase_ne_top) hW_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
  have hW_inter_real : (η₀ / 2) * (μ W).toReal ≤ (μ (W ∩ R)).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ (W ∩ R)) hW_inter_low
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_natCast] at h1
    nlinarith [hW_le_real]
  let N : Set X := ⋃ n ∈ (Finset.univ : Finset (Fin M)), ⋃ t ∈ T,
    t⁻¹ • (frontier (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open
      hR_int_fr n.1).support ∪ frontier R_int)
  let goodF : Finset (Finset G) := T.powerset.filter fun J ↦ θ * (T.card : ℝ) < (J.card : ℝ)
  let E₁ : Set X := ⋃ J ∈ goodF, ⋂ t ∈ J, t⁻¹ • W
  have hN_small : IsSmallSet G N := by
    refine IsSmallSet.biUnion_finset (G := G) Finset.univ fun n _ ↦ ?_
    refine IsSmallSet.biUnion_finset (G := G) T fun t _ ↦ ?_
    exact ((overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open hR_int_fr
      n.1).isSmallSet_frontier_support.union hR_int_fr).smul t⁻¹
  have hN_meas : MeasurableSet N :=
    MeasurableSet.biUnion (Finset.univ : Finset (Fin M)).countable_toSet fun _ _ ↦
      MeasurableSet.biUnion T.countable_toSet fun _ _ ↦
        ((isClosed_frontier.union isClosed_frontier).smul _).measurableSet
  have hN_zero : μ N = 0 := h_small_meas hN_small hN_meas
  have hE₁_open : IsOpen E₁ :=
    isOpen_biUnion fun J _ ↦ J.finite_toSet.isOpen_biInter fun t _ ↦ hW_open.smul _
  have hmem_E₁ : ∀ x : X, x ∈ E₁ ↔ θ * (T.card : ℝ) < ((T.filter fun t ↦ t • x ∈ W).card : ℝ) := by
    intro x
    constructor
    · intro hx
      rcases Set.mem_iUnion₂.1 hx with ⟨J, hJ, hxJ⟩
      have hJF := Finset.mem_filter.1 hJ
      have hJsub : J ⊆ T.filter fun t ↦ t • x ∈ W := by
        intro t ht
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hJF.1 ht, ?_⟩
        rcases Set.mem_iInter₂.1 hxJ t ht with ⟨w, hw, htw⟩
        simpa [← htw] using hw
      exact lt_of_lt_of_le hJF.2 (Nat.cast_le.2 (Finset.card_le_card hJsub))
    · intro hx
      refine Set.mem_iUnion₂.2 ⟨T.filter (fun t ↦ t • x ∈ W), ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hx⟩
      · exact Set.mem_iInter₂.2 fun t ht ↦ ⟨t • x, (Finset.mem_filter.1 ht).2, by simp⟩
  have hx_hit : ∀ x ∉ E₁ ∪ N,
      ((T.filter fun t ↦ t • x ∈ R_int \ W).card : ℝ) < (η₀ / 2) * (T.card : ℝ) := by
    intro x hx
    have hxE₁ : x ∉ E₁ := fun h ↦ hx (Or.inl h)
    have hxN : x ∉ N := fun h ↦ hx (Or.inr h)
    have hxU : x ∈ (⋃ n : Fin M, D n) := hDcov.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.1 hxU with ⟨n, hxD⟩
    let W_n : Set X :=
      (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open hR_int_fr n.1).support
    have h_ex : ∀ t : ↥T, ∃ j : Fin 3, t.1 • x ∈ partitionSet R_int W_n j := by
      intro t
      by_contra hnone
      apply hxN
      refine Set.mem_iUnion₂.2 ⟨n, Finset.mem_univ n, ?_⟩
      refine Set.mem_iUnion₂.2 ⟨t.1, t.2, ?_⟩
      have hnot : t.1 • x ∉ ⋃ j : Fin 3, partitionSet R_int W_n j := by
        simpa [Set.mem_iUnion] using hnone
      exact ⟨t.1 • x, compl_iUnion_partitionSet_subset R_int W_n hnot, by simp⟩
    choose σ hσ using h_ex
    have hx_base : x ∈ layerBase (D n) R_int W_n T σ :=
      ⟨hxD, Set.mem_iInter.2 fun t ↦ ⟨t.1 • x, hσ t, by simp⟩⟩
    by_cases hgood : σ ∈ goodSig T θ η₀
    · have hempty : (T.filter fun t ↦ t • x ∈ R_int \ W) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht hmem
        exact hmem.2 (mem_W_of_mem_layerBase η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open
          hR_int_fr hgood hx_base ht)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hW_card_le : ((T.filter fun t ↦ t • x ∈ W).card : ℝ) ≤ θ * (T.card : ℝ) := by
        by_contra hgt
        rw [not_le] at hgt
        exact hxE₁ ((hmem_E₁ x).2 hgt)
      let F0 := Finset.univ.filter fun t : ↥T ↦ σ t = 0
      let F12 := Finset.univ.filter fun t : ↥T ↦ σ t = 1 ∨ σ t = 2
      have hF0_sub : F0.image Subtype.val ⊆ T.filter fun t ↦ t • x ∈ W := by
        intro t ht
        rcases Finset.mem_image.1 ht with ⟨t', ht', rfl⟩
        refine Finset.mem_filter.2 ⟨t'.2, ?_⟩
        have h0 := (Finset.mem_filter.1 ht').2
        have hmem := hσ t'
        rw [h0, partitionSet_zero] at hmem
        exact overwriteCastle_support_mono η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open
          hR_int_fr (Nat.le_of_lt n.2) le_rfl hmem
      have hF0_card : (F0.card : ℝ) ≤ θ * (T.card : ℝ) := by
        have h1 : F0.card ≤ (T.filter fun t ↦ t • x ∈ W).card := by
          rw [← Finset.card_image_of_injective F0 Subtype.val_injective]
          exact Finset.card_le_card hF0_sub
        exact (Nat.cast_le.2 h1).trans hW_card_le
      have hsplit : F0.card + F12.card = T.card := by
        have hdisj : Disjoint F0 F12 := by
          rw [Finset.disjoint_filter]
          rintro t _ h0 (h1 | h2) <;> simp_all
        have hunion : F0 ∪ F12 = Finset.univ := by
          ext t
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            F0, F12]
          have hv := (σ t).isLt
          omega
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
      have hF12_ge : (1 - θ) * (T.card : ℝ) ≤ ((goodShape T σ).card : ℝ) := by
        have hF12_eq : (goodShape T σ).card = F12.card := by
          dsimp [goodShape, F12]
          exact Finset.card_image_of_injective _ Subtype.val_injective
        have hsplitR : (F0.card : ℝ) + (F12.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hsplit
        rw [hF12_eq]
        linarith
      have hcore_lt : ((goodCore T σ).card : ℝ) < (η₀ / 2) * (T.card : ℝ) := by
        by_contra hge
        rw [not_lt] at hge
        exact hgood (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF12_ge, hge⟩)
      have hsub_core : (T.filter fun t ↦ t • x ∈ R_int \ W) ⊆ goodCore T σ := by
        intro t ht
        rcases Finset.mem_filter.1 ht with ⟨htT, ⟨htR, htW⟩⟩
        refine Finset.mem_image.2 ⟨⟨t, htT⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hmem := hσ ⟨t, htT⟩
        have hne0 : σ ⟨t, htT⟩ ≠ 0 := fun h0 ↦ by
          rw [h0, partitionSet_zero] at hmem
          exact htW (overwriteCastle_support_mono η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open
            hR_int_fr (Nat.le_of_lt n.2) le_rfl hmem)
        have hne2 : σ ⟨t, htT⟩ ≠ 2 := fun h2 ↦ by
          rw [h2, partitionSet_two] at hmem
          exact hmem.2 (subset_closure htR)
        have hv := (σ ⟨t, htT⟩).isLt
        omega
      exact (Nat.cast_le.2 (Finset.card_le_card hsub_core)).trans_lt hcore_lt
  have hsum_card_eq : ∀ {E : Set X} (x : X) [DecidablePred (fun t : G ↦ t • x ∈ E)],
      ((T.filter fun t ↦ t • x ∈ E).card : ℝ≥0∞) =
        ∑ t ∈ T, (t⁻¹ • E).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    intro E x _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hx : t • x ∈ E
    · have hx' : x ∈ t⁻¹ • E := ⟨t • x, hx, by simp⟩
      simp [hx, hx']
    · have hx' : x ∉ t⁻¹ • E := fun ⟨y, hy, hty⟩ ↦ hx (by simpa [← hty] using hy)
      simp [hx, hx']
  have hE₁_le : (μ E₁).toReal ≤ (μ W).toReal / θ := by
    have hmeas : ∀ t ∈ T, MeasurableSet (t⁻¹ • W) := fun t _ ↦ (hW_open.smul t⁻¹).measurableSet
    have hint_le : ENNReal.ofReal (θ * (T.card : ℝ)) * μ E₁ ≤ (T.card : ℝ≥0∞) * μ W := by
      calc
        ENNReal.ofReal (θ * (T.card : ℝ)) * μ E₁
            = ∫⁻ x in E₁, ENNReal.ofReal (θ * (T.card : ℝ)) ∂μ := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in E₁, ∑ t ∈ T, (t⁻¹ • W).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
              refine setLIntegral_mono' hE₁_open.measurableSet fun x hx ↦ ?_
              rw [← hsum_card_eq x, ← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal ((hmem_E₁ x).1 hx).le
        _ ≤ ∫⁻ x, ∑ t ∈ T, (t⁻¹ • W).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ :=
              setLIntegral_le_lintegral _ _
        _ = ∑ t ∈ T, μ (t⁻¹ • W) := lintegral_finset_sum_indicator_one μ T _ hmeas
        _ = (T.card : ℝ≥0∞) * μ W := by
              simp_rw [MeasureTheory.measure_smul]
              rw [Finset.sum_const, nsmul_eq_mul]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ W)) hint_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_natCast] at hreal
    rw [le_div_iff₀ hθ_pos]
    nlinarith [hT_pos]
  have hR_int_sdiff_le : (μ (R_int \ W)).toReal ≤ (μ W).toReal / θ + η₀ / 2 := by
    have hRW_meas : MeasurableSet (R_int \ W) :=
      hR_int_open.measurableSet.diff hW_open.measurableSet
    have hmeas : ∀ t ∈ T, MeasurableSet (t⁻¹ • (R_int \ W)) := fun t _ ↦ by
      have : t⁻¹ • (R_int \ W) = (fun x ↦ t • x) ⁻¹' (R_int \ W) := by
        ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
      rw [this]
      exact hRW_meas.preimage (continuous_const_smul t).measurable
    have hUN_meas : MeasurableSet (E₁ ∪ N) := hE₁_open.measurableSet.union hN_meas
    have hint_eq : (T.card : ℝ≥0∞) * μ (R_int \ W) =
        ∫⁻ x, ∑ t ∈ T, (t⁻¹ • (R_int \ W)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_finset_sum_indicator_one μ T _ hmeas]
      simp_rw [MeasureTheory.measure_smul]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hint_split := lintegral_add_compl
      (fun x ↦ ∑ t ∈ T, (t⁻¹ • (R_int \ W)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) hUN_meas (μ := μ)
    have h_part1 : (∫⁻ x in (E₁ ∪ N),
        ∑ t ∈ T, (t⁻¹ • (R_int \ W)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ) ≤
        (T.card : ℝ≥0∞) * μ E₁ := by
      calc
        ∫⁻ x in (E₁ ∪ N), ∑ t ∈ T, (t⁻¹ • (R_int \ W)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ
            ≤ ∫⁻ _ in (E₁ ∪ N), (T.card : ℝ≥0∞) ∂μ := by
              refine setLIntegral_mono' hUN_meas fun x _ ↦ ?_
              rw [← hsum_card_eq x]
              exact Nat.cast_le.2 (Finset.card_filter_le T _)
        _ = (T.card : ℝ≥0∞) * μ (E₁ ∪ N) := setLIntegral_const _ _
        _ ≤ (T.card : ℝ≥0∞) * (μ E₁ + μ N) := by gcongr; exact measure_union_le E₁ N
        _ = (T.card : ℝ≥0∞) * μ E₁ := by rw [hN_zero, add_zero]
    have h_part2 : (∫⁻ x in (E₁ ∪ N)ᶜ,
        ∑ t ∈ T, (t⁻¹ • (R_int \ W)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ) ≤
        ENNReal.ofReal ((η₀ / 2) * (T.card : ℝ)) := by
      calc
        ∫⁻ x in (E₁ ∪ N)ᶜ, ∑ t ∈ T, (t⁻¹ • (R_int \ W)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ
            ≤ ∫⁻ _ in (E₁ ∪ N)ᶜ, ENNReal.ofReal ((η₀ / 2) * (T.card : ℝ)) ∂μ := by
              refine setLIntegral_mono' hUN_meas.compl fun x hx ↦ ?_
              rw [← hsum_card_eq x, ← ENNReal.ofReal_natCast]
              refine ENNReal.ofReal_le_ofReal ?_
              convert (hx_hit x hx).le
        _ = ENNReal.ofReal ((η₀ / 2) * (T.card : ℝ)) * μ (E₁ ∪ N)ᶜ := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((η₀ / 2) * (T.card : ℝ)) * 1 := by
              gcongr; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        _ = ENNReal.ofReal ((η₀ / 2) * (T.card : ℝ)) := mul_one _
    have htot : (T.card : ℝ≥0∞) * μ (R_int \ W) ≤
        (T.card : ℝ≥0∞) * μ E₁ + ENNReal.ofReal ((η₀ / 2) * (T.card : ℝ)) := by
      rw [hint_eq, ← hint_split]
      exact add_le_add h_part1 h_part2
    have htotR := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _),
        ENNReal.ofReal_ne_top⟩) htot
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _))
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at htotR
    have hdiv : (μ (R_int \ W)).toReal ≤ (μ E₁).toReal + η₀ / 2 := by
      nlinarith [hT_pos]
    linarith [hE₁_le]
  have h_gain : η₀ ≤ (μ R).toReal → θ * η₀ ^ 2 / 8 < (μ (W ∩ R)).toReal := by
    intro hR_ge
    have hRsdiff0 : μ (R \ R_int) = 0 :=
      h_small_meas hR_sdiff_small (hR_closed.measurableSet.diff hR_int_open.measurableSet)
    have hR_le : (μ R).toReal ≤ (μ (W ∩ R)).toReal + (μ (R_int \ W)).toReal := by
      have hsub1 : R ⊆ (R \ R_int) ∪ (W ∩ R) ∪ (R_int \ W) := by
        intro x hxR
        by_cases hxint : x ∈ R_int
        · by_cases hxW : x ∈ W
          · exact Or.inl (Or.inr ⟨hxW, hxR⟩)
          · exact Or.inr ⟨hxint, hxW⟩
        · exact Or.inl (Or.inl ⟨hxR, hxint⟩)
      have hμ_sub : μ R ≤ μ (W ∩ R) + μ (R_int \ W) := by
        calc
          μ R ≤ μ ((R \ R_int) ∪ (W ∩ R) ∪ (R_int \ W)) := measure_mono hsub1
          _ ≤ μ ((R \ R_int) ∪ (W ∩ R)) + μ (R_int \ W) := measure_union_le _ _
          _ ≤ (μ (R \ R_int) + μ (W ∩ R)) + μ (R_int \ W) := by
                gcongr; exact measure_union_le _ _
          _ = μ (W ∩ R) + μ (R_int \ W) := by rw [hRsdiff0, zero_add]
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hμ_sub
      rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hr
    have hW_upp : (μ W).toReal ≤ (2 / η₀) * (μ (W ∩ R)).toReal := by
      have h1 := mul_le_mul_of_nonneg_left hW_inter_real (show (0 : ℝ) ≤ 2 / η₀ by positivity)
      have h2 : (2 / η₀) * (η₀ / 2) = 1 := by field_simp
      linarith [show (2 / η₀) * ((η₀ / 2) * (μ W).toReal) = (μ W).toReal by
        rw [← mul_assoc, h2, one_mul]]
    have hcomb : η₀ / 2 ≤ (1 + 2 / (θ * η₀)) * (μ (W ∩ R)).toReal := by
      have hE : (μ W).toReal / θ ≤ (2 / (θ * η₀)) * (μ (W ∩ R)).toReal := by
        rw [div_eq_mul_inv, mul_comm _ θ⁻¹, show (2 / (θ * η₀)) * (μ (W ∩ R)).toReal =
          θ⁻¹ * ((2 / η₀) * (μ (W ∩ R)).toReal) by ring]
        exact mul_le_mul_of_nonneg_left hW_upp (inv_nonneg.2 hθ_pos.le)
      linarith [hR_le, hR_int_sdiff_le]
    have h1lt : 1 + 2 / (θ * η₀) < 4 / (θ * η₀) := by
      have hθn_pos : 0 < θ * η₀ := mul_pos hθ_pos hη₀_pos
      have hθn_le : θ * η₀ < 1 / 4 := by nlinarith
      have h2lt : 2 / (θ * η₀) - 1 > 0 := by
        rw [gt_iff_lt, sub_pos, lt_div_iff₀ hθn_pos]
        linarith
      have : 1 < 2 / (θ * η₀) := by linarith
      linarith [show (4 / (θ * η₀) : ℝ) = 2 / (θ * η₀) + 2 / (θ * η₀) by ring]
    have h_wr_nonneg : 0 ≤ (μ (W ∩ R)).toReal := ENNReal.toReal_nonneg
    have h_wr_pos : 0 < (μ (W ∩ R)).toReal := by
      by_contra h0
      rw [not_lt] at h0
      have h0eq : (μ (W ∩ R)).toReal = 0 := le_antisymm h0 h_wr_nonneg
      rw [h0eq, mul_zero] at hcomb
      linarith
    have hstrict : η₀ / 2 < (4 / (θ * η₀)) * (μ (W ∩ R)).toReal :=
      lt_of_le_of_lt hcomb (mul_lt_mul_of_pos_right h1lt h_wr_pos)
    have hfinal := mul_lt_mul_of_pos_left hstrict (show 0 < θ * η₀ / 4 by positivity)
    have hlhs : (θ * η₀ / 4) * (η₀ / 2) = θ * η₀ ^ 2 / 8 := by ring
    have hrhs : (θ * η₀ / 4) * ((4 / (θ * η₀)) * (μ (W ∩ R)).toReal) = (μ (W ∩ R)).toReal := by
      field_simp
    linarith [hlhs, hrhs]
  let badLayers : Set X := ⋃ h ∈ H₀, ⋃ n ∈ (Finset.univ.filter (fun n : Fin M ↦ n.1 < M)),
    ⋃ σ ∈ goodSig T θ η₀, ⋃ t ∈ T \ (h⁻¹ • T),
      (h * t) • layerBase (D n) R_int
        (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open hR_int_fr n.1).support T σ
  let badFr : Set X := ⋃ h ∈ H₀, h • frontier W
  have h_sdiff_sub : V \ C'.support ⊆ badFr ∪ badLayers := by
    rintro z ⟨hzV, hznC'⟩
    have hznW : z ∉ W := fun h ↦ hznC' (hW_sub_C' h)
    have hznTrim : z ∉ C_trim.support := fun h ↦ hznC' (by rw [hC'_supp]; exact Or.inl h)
    rw [C.mem_support_iff] at hzV
    rcases hzV with ⟨i, s₁, hs₁, ⟨x, hxBase, rfl⟩⟩
    have hxnTrim : x ∉ trimmedBase i := fun h ↦
      hznTrim (C_trim.mem_support_iff.2 ⟨i, s₁, hs₁, ⟨x, h, rfl⟩⟩)
    have hxU := not_not.1 fun h ↦ hxnTrim ⟨hxBase, h⟩
    rcases Set.mem_iUnion₂.1 hxU with ⟨s₂, hs₂, ⟨w, hw_cl, hsw⟩⟩
    have hs₂x : s₂ • x ∈ closure W := by simpa [← hsw] using hw_cl
    have hs₁K : s₁ ∈ K_old :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hs₁⟩)
    have hs₂K : s₂ ∈ K_old :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hs₂⟩)
    let h : G := s₁ * s₂⁻¹
    have hhH₀ : h ∈ H₀ :=
      Finset.mem_mul.2 ⟨s₁, hs₁K, s₂⁻¹, Finset.mem_inv.2 ⟨s₂, hs₂K, rfl⟩, rfl⟩
    by_cases hs₂W : s₂ • x ∈ W
    · right
      rw [show W = (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open
        hR_int_fr M).support from rfl,
        overwriteCastle_support η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open hR_int_fr le_rfl]
        at hs₂W
      simp only [Set.mem_iUnion, Set.mem_ite_empty_right, exists_prop] at hs₂W
      rcases hs₂W with ⟨n, hnM, σ, hσ, t, ht_shape, ⟨y, hy_base, hty⟩⟩
      dsimp only at hty
      have htT : t ∈ T := goodShape_subset T σ ht_shape
      have hht_nT : h * t ∉ T := by
        intro hmem
        apply hznW
        have hz_eq : s₁ • x = (h * t) • y := by
          rw [mul_smul, hty]
          simp [h, mul_smul]
        dsimp only
        rw [hz_eq]
        exact mem_W_of_mem_layerBase η₀ hT_K₁ hstab hDo hDsmall hDdisj hR_int_open hR_int_fr
          hσ hy_base hmem
      have ht_sdiff : t ∈ T \ (h⁻¹ • T) := by
        refine Finset.mem_sdiff.2 ⟨htT, fun hmem ↦ hht_nT ?_⟩
        rcases Finset.mem_smul_finset.1 hmem with ⟨u, hu, hu_eq⟩
        have : h * t = u := by
          calc
            h * t = h * (h⁻¹ • u) := by rw [hu_eq]
            _ = u := by rw [smul_eq_mul, mul_inv_cancel_left]
        rwa [this]
      refine Set.mem_iUnion₂.2 ⟨h, hhH₀, ?_⟩
      refine Set.mem_iUnion₂.2 ⟨n, Finset.mem_filter.2 ⟨Finset.mem_univ n, hnM⟩, ?_⟩
      refine Set.mem_iUnion₂.2 ⟨σ, hσ, ?_⟩
      refine Set.mem_iUnion₂.2 ⟨t, ht_sdiff, y, hy_base, ?_⟩
      dsimp only
      rw [mul_smul, hty]
      simp [h, mul_smul]
    · left
      refine Set.mem_iUnion₂.2 ⟨h, hhH₀, s₂ • x, ?_, ?_⟩
      · exact ⟨hs₂x, by rwa [hW_open.interior_eq]⟩
      · dsimp only
        simp [h, mul_smul]
  have hbadFr_zero : μ badFr = 0 := by
    have hsm : IsSmallSet G badFr :=
      IsSmallSet.biUnion_finset (G := G) H₀ fun h _ ↦ hW_fr.smul h
    have hms : MeasurableSet badFr :=
      MeasurableSet.biUnion H₀.countable_toSet fun h _ ↦ (isClosed_frontier.smul h).measurableSet
    exact h_small_meas hsm hms
  have hsdiff_meas : (μ (V \ C'.support)).toReal < θ * η₀ ^ 2 / 32 := by
    have hle_bad : μ (V \ C'.support) ≤ μ badLayers := by
      calc
        μ (V \ C'.support) ≤ μ (badFr ∪ badLayers) := measure_mono h_sdiff_sub
        _ ≤ μ badFr + μ badLayers := measure_union_le _ _
        _ = μ badLayers := by rw [hbadFr_zero, zero_add]
    have hbad_le : μ badLayers ≤
        ∑ h ∈ H₀, ((T \ (h⁻¹ • T)).card : ℝ≥0∞) * baseSum := by
      calc
        μ badLayers ≤ ∑ h ∈ H₀, ∑ n ∈ Finset.univ.filter (fun n : Fin M ↦ n.1 < M),
            ∑ σ ∈ goodSig T θ η₀, ∑ t ∈ T \ (h⁻¹ • T),
              μ ((h * t) • layerBase (D n) R_int (overwriteCastle η₀ hT_K₁ hstab hDo hDsmall
                hDdisj hR_int_open hR_int_fr n.1).support T σ) := by
              refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
              refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
              refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
              exact measure_biUnion_finset_le _ _
        _ = ∑ h ∈ H₀, ((T \ (h⁻¹ • T)).card : ℝ≥0∞) * baseSum := by
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              simp_rw [MeasureTheory.measure_smul, Finset.sum_const, nsmul_eq_mul,
                ← Finset.mul_sum]
              dsimp only [baseSum]
    have hsum_ne_top : (∑ h ∈ H₀, ((T \ (h⁻¹ • T)).card : ℝ≥0∞) * baseSum) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hbase_ne_top
    have hreal := ENNReal.toReal_mono hsum_ne_top (hle_bad.trans hbad_le)
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      hbase_ne_top)] at hreal
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hW_le_1 : (μ W).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ W)).trans_eq (measure_univ (μ := μ)))
      simpa using h
    have h_card_base : (T.card : ℝ) * baseSum.toReal ≤ 2 := by linarith
    have h_sum_lt : ∑ h ∈ H₀, ((T \ (h⁻¹ • T)).card : ℝ) * baseSum.toReal ≤
        ∑ _h ∈ H₀, α * ((T.card : ℝ) * baseSum.toReal) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hT_sdiff h hh).le ENNReal.toReal_nonneg
    have h_sum_const : ∑ _h ∈ H₀, α * ((T.card : ℝ) * baseSum.toReal) ≤
        (H₀.card : ℝ) * (2 * α) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have : α * ((T.card : ℝ) * baseSum.toReal) ≤ 2 * α := by
        nlinarith [hα_pos.le]
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have hα_bound : (H₀.card : ℝ) * (2 * α) < θ * η₀ ^ 2 / 32 := by
      have hα_le : α ≤ θ * η₀ ^ 2 / (64 * ((H₀.card : ℝ) + 1)) := min_le_right _ _
      have h1 : (H₀.card : ℝ) * (2 * α) ≤
          (H₀.card : ℝ) * (2 * (θ * η₀ ^ 2 / (64 * ((H₀.card : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_le (by norm_num))
          (Nat.cast_nonneg _)
      have h2 : (H₀.card : ℝ) / ((H₀.card : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have h3 : (H₀.card : ℝ) * (2 * (θ * η₀ ^ 2 / (64 * ((H₀.card : ℝ) + 1)))) =
          ((H₀.card : ℝ) / ((H₀.card : ℝ) + 1)) * (θ * η₀ ^ 2 / 32) := by
        field_simp
        ring
      rw [h3] at h1
      have hpos : 0 < θ * η₀ ^ 2 / 32 := by positivity
      linarith [mul_lt_of_lt_one_left hpos h2]
    linarith [hreal, h_sum_lt, h_sum_const, hα_bound]
  have hC'_ge_base : (μ V).toReal - (μ (V \ C'.support)).toReal + (μ (W ∩ R)).toReal ≤
      (μ C'.support).toReal := by
    have hdisj : Disjoint (V \ (V \ C'.support)) (W ∩ R) := by
      rw [Set.disjoint_left]
      intro x hxV hxWR
      exact hxWR.2 hxV.1
    have hsub : (V \ (V \ C'.support)) ∪ (W ∩ R) ⊆ C'.support := by
      rintro x (⟨hxV, hxn⟩ | ⟨hxW, _⟩)
      · exact not_not.1 fun h ↦ hxn ⟨hxV, h⟩
      · exact hW_sub_C' hxW
    have hmeas1 : MeasurableSet (V \ (V \ C'.support)) :=
      hV_open.measurableSet.diff (hV_open.measurableSet.diff C'.isOpen_support.measurableSet)
    have hmeas2 : MeasurableSet (W ∩ R) :=
      hW_open.measurableSet.inter hR_closed.measurableSet
    have hμ_le : μ (V \ (V \ C'.support)) + μ (W ∩ R) ≤ μ C'.support := by
      rw [← measure_union hdisj hmeas2]
      exact measure_mono hsub
    have hμ_diff : μ V ≤ μ (V \ (V \ C'.support)) + μ (V \ C'.support) := by
      calc
        μ V ≤ μ ((V \ (V \ C'.support)) ∪ (V \ C'.support)) :=
              measure_mono fun x hx ↦ by by_cases h : x ∈ V \ C'.support <;> simp [hx]
        _ ≤ μ (V \ (V \ C'.support)) + μ (V \ C'.support) := measure_union_le _ _
    have hr1 := ENNReal.toReal_mono (measure_ne_top μ C'.support) hμ_le
    have hr2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hμ_diff
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hr1 hr2
    linarith
  refine ⟨by linarith [show 0 ≤ (μ (W ∩ R)).toReal from ENNReal.toReal_nonneg], fun hR ↦ ?_⟩
  have hgain := h_gain hR
  have hpos : 0 ≤ θ * η₀ ^ 2 := by positivity
  dsimp only [V] at hC'_ge_base hsdiff_meas
  linarith [hC'_ge_base, hsdiff_meas, hgain, hpos]

end CastleStep

end PaperLib.Dynamics

