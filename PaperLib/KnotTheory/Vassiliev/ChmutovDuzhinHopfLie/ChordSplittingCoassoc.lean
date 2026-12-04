/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.ChordSplitting

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Coassociativity of Chord-Subset Splitting

This module proves coassociativity for the chord-subset splitting functional `splitEval` by
identifying iterated two-way splits `(A, B, (A ∪ B)ᶜ)` with ordered three-way chord-closed
partitions using standard Lean axioms.
-/

public section

open scoped BigOperators
open Combinatorics PaperLib.KnotTheory.Vassiliev TauCeti

namespace KnotTheory.Vassiliev

private theorem restrictMatching_restrictMatching {k : ℕ}
    (p : PerfectMatching (Fin (2 * k)))
    (S : Finset (Fin (2 * k))) (hS : ∀ x, p.val x ∈ S ↔ x ∈ S)
    (T : Finset (Fin (2 * (S.card / 2))))
    (hT : ∀ i, (restrictMatching p S hS).val i ∈ T ↔ i ∈ T)
    (A : Finset (Fin (2 * k))) (hA : ∀ x, p.val x ∈ A ↔ x ∈ A)
    (hAS : A ⊆ S) (hAT : ∀ i : Fin (2 * (S.card / 2)), i ∈ T ↔ (restrictEquiv p S hS i).1 ∈ A) :
    ∃ _ : T.card / 2 = A.card / 2,
      HEq (ChordDiagram.mk (restrictMatching (restrictMatching p S hS) T hT))
        (ChordDiagram.mk (restrictMatching p A hA)) := by
  let r := restrictMatching p S hS
  let e : T ≃ A :=
    { toFun := fun x ↦ ⟨(restrictEquiv p S hS x.1).1, (hAT x.1).mp x.2⟩
      invFun := fun y ↦
        ⟨(restrictEquiv p S hS).symm ⟨y.1, hAS y.2⟩,
          (hAT _).mpr (by simp only [Equiv.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only
        have hx : (⟨(restrictEquiv p S hS x.1).1, hAS ((hAT x.1).mp x.2)⟩ : S) =
            restrictEquiv p S hS x.1 := Subtype.ext rfl
        rw [hx, Equiv.symm_apply_apply])
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only
        have hy := congrArg Subtype.val
          ((restrictEquiv p S hS).apply_symm_apply ⟨y.1, hAS y.2⟩)
        exact hy) }
  have hTcard : T.card = A.card := by
    rw [← Fintype.card_coe T, Fintype.card_congr e, Fintype.card_coe A]
  have hcard : T.card / 2 = A.card / 2 := congrArg (· / 2) hTcard
  refine ⟨hcard, ?_⟩
  have he_perm : ∀ x : T, p.val (e x).1 = (e ⟨r.val x.1, (hT x.1).mpr x.2⟩).1 := fun x ↦ by
    dsimp only [e, Equiv.coe_fn_mk]
    exact (restrictMatching_val_eq_iff p S hS x.1 (r.val x.1)).mp rfl
  have he_mono : StrictMono (fun i : Fin (2 * (T.card / 2)) ↦
      (e (restrictEquiv r T hT i) : Fin (2 * k))) := fun a b hab ↦
    (restrictEquiv_strictMono p S hS)
      ((restrictEquiv_strictMono r T hT) hab)
  have heq := restrictMatching_eq_of_strictMono r p T A hT hA hcard e he_perm he_mono
  have hcd := congrArg ChordDiagram.mk heq
  rw [castMatching_chordDiagram hcard] at hcd
  exact (eqRec_heq hcard _).symm.trans (heq_of_eq hcd)

private abbrev SplitThree {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :=
  { T : Finset (Fin (2 * k)) × Finset (Fin (2 * k)) //
    (∀ x, p.val x ∈ T.1 ↔ x ∈ T.1) ∧ (∀ x, p.val x ∈ T.2 ↔ x ∈ T.2) ∧ Disjoint T.1 T.2 }

private theorem splitThree_union_inv {k : ℕ} {p : PerfectMatching (Fin (2 * k))}
    (T : SplitThree p) (x : Fin (2 * k)) :
    p.val x ∈ T.1.1 ∪ T.1.2 ↔ x ∈ T.1.1 ∪ T.1.2 := by
  simp only [Finset.mem_union, T.2.1 x, T.2.2.1 x]

private theorem restrictEquiv_congr_val {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    {S₁ S₂ : Finset (Fin (2 * k))} (h1 : ∀ x, p.val x ∈ S₁ ↔ x ∈ S₁)
    (h2 : ∀ x, p.val x ∈ S₂ ↔ x ∈ S₂) (hS : S₁ = S₂)
    {i₁ : Fin (2 * (S₁.card / 2))} {i₂ : Fin (2 * (S₂.card / 2))} (hi : i₁.1 = i₂.1) :
    (restrictEquiv p S₁ h1 i₁).1 = (restrictEquiv p S₂ h2 i₂).1 := by
  subst hS
  have : i₁ = i₂ := Fin.ext hi
  subst this
  rfl

private theorem splitSet_sigma_ext {k : ℕ} {p : PerfectMatching (Fin (2 * k))}
    {S₁ S₂ : SplitSet p} (hS : S₁.1 = S₂.1)
    {T₁ : SplitSet (restrictMatching p S₁.1 S₁.2)}
    {T₂ : SplitSet (restrictMatching p S₂.1 S₂.2)}
    (hT : ∀ i₁ i₂, i₁.1 = i₂.1 → (i₁ ∈ T₁.1 ↔ i₂ ∈ T₂.1)) :
    (⟨S₁, T₁⟩ : Σ S : SplitSet p, SplitSet (restrictMatching p S.1 S.2)) = ⟨S₂, T₂⟩ := by
  rcases S₁ with ⟨S₁v, h1⟩
  rcases S₂ with ⟨S₂v, h2⟩
  dsimp only at hS
  subst hS
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by ext i; exact hT i i rfl)))

private noncomputable def splitThreeLeftEquiv {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    (Σ S : SplitSet p, SplitSet (restrictMatching p S.1 S.2)) ≃ SplitThree p where
  toFun := fun ⟨S, T⟩ ↦
    let A := Finset.univ.filter fun x : Fin (2 * k) ↦
      ∃ hx : x ∈ S.1, (restrictEquiv p S.1 S.2).symm ⟨x, hx⟩ ∈ T.1
    let B := S.1 \ A
    have hA : ∀ x, p.val x ∈ A ↔ x ∈ A := fun x ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpx, hpT⟩
        have hx : x ∈ S.1 := (S.2 x).mp hpx
        refine ⟨hx, ?_⟩
        have hval := (restrictMatching_val_eq_iff p S.1 S.2
          ((restrictEquiv p S.1 S.2).symm ⟨x, hx⟩)
          ((restrictEquiv p S.1 S.2).symm ⟨p.val x, hpx⟩)).mpr (by
            simp only [Equiv.apply_symm_apply])
        rw [← hval] at hpT
        exact (T.2 _).mp hpT
      · rintro ⟨hx, hxT⟩
        have hpx : p.val x ∈ S.1 := (S.2 x).mpr hx
        refine ⟨hpx, ?_⟩
        have hval := (restrictMatching_val_eq_iff p S.1 S.2
          ((restrictEquiv p S.1 S.2).symm ⟨x, hx⟩)
          ((restrictEquiv p S.1 S.2).symm ⟨p.val x, hpx⟩)).mpr (by
            simp only [Equiv.apply_symm_apply])
        rw [← hval]
        exact (T.2 _).mpr hxT
    have hB : ∀ x, p.val x ∈ B ↔ x ∈ B := fun x ↦ by
      simp only [B, Finset.mem_sdiff, S.2 x, hA x]
    ⟨(A, B), hA, hB, disjoint_sdiff_self_right⟩
  invFun := fun P ↦
    let S : SplitSet p := ⟨P.1.1 ∪ P.1.2, splitThree_union_inv P⟩
    let T : SplitSet (restrictMatching p S.1 S.2) :=
      ⟨Finset.univ.filter fun i ↦ (restrictEquiv p S.1 S.2 i).1 ∈ P.1.1, fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval := (restrictMatching_val_eq_iff p S.1 S.2 i
          ((restrictMatching p S.1 S.2).val i)).mp rfl
        rw [← hval]
        exact P.2.1 _⟩
    ⟨S, T⟩
  left_inv := fun ⟨S, T⟩ ↦ by
    let A := Finset.univ.filter (fun x : Fin (2 * k) ↦
      ∃ hx : x ∈ S.1, (restrictEquiv p S.1 S.2).symm ⟨x, hx⟩ ∈ T.1)
    have hS : A ∪ (S.1 \ A) = S.1 := by
      ext x
      simp only [A, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases ht : (restrictEquiv p S.1 S.2).symm ⟨x, hx⟩ ∈ T.1
        · exact Or.inl ⟨hx, ht⟩
        · exact Or.inr ⟨hx, fun ⟨_, ht'⟩ ↦ ht ht'⟩
    have hT : ∀ i : Fin (2 * (S.1.card / 2)),
        (restrictEquiv p S.1 S.2 i).1 ∈ A ↔ i ∈ T.1 := by
      intro i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hi⟩
        have hsub : (⟨(restrictEquiv p S.1 S.2 i).1, hx⟩ : S.1) = restrictEquiv p S.1 S.2 i :=
          Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply] at hi
        exact hi
      · intro hi
        refine ⟨(restrictEquiv p S.1 S.2 i).2, ?_⟩
        have hsub : (⟨(restrictEquiv p S.1 S.2 i).1, (restrictEquiv p S.1 S.2 i).2⟩ : S.1) =
            restrictEquiv p S.1 S.2 i := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
        exact hi
    refine splitSet_sigma_ext hS fun i₁ i₂ hi ↦ ?_
    dsimp only
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [restrictEquiv_congr_val p _ S.2 hS hi]
    exact hT i₂
  right_inv := fun P ↦ Subtype.ext (Prod.ext
    (by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hx, hi⟩
        simpa only [Equiv.apply_symm_apply] using hi
      · intro hx
        refine ⟨Or.inl hx, ?_⟩
        simpa only [Equiv.apply_symm_apply] using hx)
    (by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hxA | hxB, hnot⟩
        · exfalso
          apply hnot
          refine ⟨Or.inl hxA, ?_⟩
          simpa only [Equiv.apply_symm_apply] using hxA
        · exact hxB
      · intro hxB
        refine ⟨Or.inr hxB, ?_⟩
        rintro ⟨_, hi⟩
        simp only [Equiv.apply_symm_apply] at hi
        exact Finset.disjoint_left.mp P.2.2.2 hi hxB))

private noncomputable def splitThreeRightEquiv {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    (Σ U : SplitSet p, SplitSet (restrictMatching p U.1ᶜ (splitCompl_inv U.2))) ≃ SplitThree p where
  toFun := fun ⟨U, T⟩ ↦
    let A := U.1
    let B := Finset.univ.filter fun x : Fin (2 * k) ↦
      ∃ hx : x ∈ U.1ᶜ, (restrictEquiv p U.1ᶜ (splitCompl_inv U.2)).symm ⟨x, hx⟩ ∈ T.1
    have hB : ∀ x, p.val x ∈ B ↔ x ∈ B := fun x ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpx, hpT⟩
        have hx : x ∈ U.1ᶜ := (splitCompl_inv U.2 x).mp hpx
        refine ⟨hx, ?_⟩
        have hval := (restrictMatching_val_eq_iff p U.1ᶜ (splitCompl_inv U.2)
          ((restrictEquiv p U.1ᶜ (splitCompl_inv U.2)).symm ⟨x, hx⟩)
          ((restrictEquiv p U.1ᶜ (splitCompl_inv U.2)).symm ⟨p.val x, hpx⟩)).mpr (by
            simp only [Equiv.apply_symm_apply])
        rw [← hval] at hpT
        exact (T.2 _).mp hpT
      · rintro ⟨hx, hxT⟩
        have hpx : p.val x ∈ U.1ᶜ := (splitCompl_inv U.2 x).mpr hx
        refine ⟨hpx, ?_⟩
        have hval := (restrictMatching_val_eq_iff p U.1ᶜ (splitCompl_inv U.2)
          ((restrictEquiv p U.1ᶜ (splitCompl_inv U.2)).symm ⟨x, hx⟩)
          ((restrictEquiv p U.1ᶜ (splitCompl_inv U.2)).symm ⟨p.val x, hpx⟩)).mpr (by
            simp only [Equiv.apply_symm_apply])
        rw [← hval]
        exact (T.2 _).mpr hxT
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hxB
      exact hxB.1 hxA
    ⟨(A, B), U.2, hB, hdisj⟩
  invFun := fun P ↦
    let U : SplitSet p := ⟨P.1.1, P.2.1⟩
    let T : SplitSet (restrictMatching p U.1ᶜ (splitCompl_inv U.2)) :=
      ⟨Finset.univ.filter fun i ↦
          (restrictEquiv p U.1ᶜ (splitCompl_inv U.2) i).1 ∈ P.1.2, fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval := (restrictMatching_val_eq_iff p U.1ᶜ (splitCompl_inv U.2) i
          ((restrictMatching p U.1ᶜ (splitCompl_inv U.2)).val i)).mp rfl
        rw [← hval]
        exact P.2.2.1 _⟩
    ⟨U, T⟩
  left_inv := fun ⟨U, T⟩ ↦ by
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hi⟩
        have hsub : (⟨(restrictEquiv p U.1ᶜ (splitCompl_inv U.2) i).1, hx⟩ : ↥(U.1ᶜ)) =
            restrictEquiv p U.1ᶜ (splitCompl_inv U.2) i := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply] at hi
        exact hi
      · intro hi
        refine ⟨(restrictEquiv p U.1ᶜ (splitCompl_inv U.2) i).2, ?_⟩
        have hsub : (⟨(restrictEquiv p U.1ᶜ (splitCompl_inv U.2) i).1,
            (restrictEquiv p U.1ᶜ (splitCompl_inv U.2) i).2⟩ : ↥(U.1ᶜ)) =
            restrictEquiv p U.1ᶜ (splitCompl_inv U.2) i := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
        exact hi)))
  right_inv := fun P ↦ Subtype.ext (Prod.ext rfl (by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hi⟩
      simpa only [Equiv.apply_symm_apply] using hi
    · intro hx
      have hxc : x ∈ P.1.1ᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp P.2.2.2 hx)
      refine ⟨hxc, ?_⟩
      simpa only [Equiv.apply_symm_apply] using hx))

private theorem splitThreeLeftEquiv_symm_fst {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (P : SplitThree p) : ((splitThreeLeftEquiv p).symm P).1.1 = P.1.1 ∪ P.1.2 :=
  rfl

private theorem splitThreeLeftEquiv_symm_snd {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (P : SplitThree p)
    (i : Fin (2 * (((splitThreeLeftEquiv p).symm P).1.1.card / 2))) :
    i ∈ ((splitThreeLeftEquiv p).symm P).2.1 ↔
      (restrictEquiv p ((splitThreeLeftEquiv p).symm P).1.1
        ((splitThreeLeftEquiv p).symm P).1.2 i).1 ∈ P.1.1 := by
  unfold splitThreeLeftEquiv at *
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem splitThreeRightEquiv_symm_fst {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (P : SplitThree p) : ((splitThreeRightEquiv p).symm P).1.1 = P.1.1 :=
  rfl

private theorem splitThreeRightEquiv_symm_snd {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (P : SplitThree p)
    (i : Fin (2 * (((splitThreeRightEquiv p).symm P).1.1ᶜ.card / 2))) :
    i ∈ ((splitThreeRightEquiv p).symm P).2.1 ↔
      (restrictEquiv p ((splitThreeRightEquiv p).symm P).1.1ᶜ
        (splitCompl_inv ((splitThreeRightEquiv p).symm P).1.2) i).1 ∈ P.1.2 := by
  unfold splitThreeRightEquiv at *
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem h3_heq {M : Type*}
    (h : ∀ {a b c : ℕ}, ChordDiagram a → ChordDiagram b → ChordDiagram c → M)
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {x₁ : ChordDiagram a₁} {x₂ : ChordDiagram a₂}
    {y₁ : ChordDiagram b₁} {y₂ : ChordDiagram b₂}
    {z₁ : ChordDiagram c₁} {z₂ : ChordDiagram c₂}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (hz : HEq z₁ z₂) :
    h x₁ y₁ z₁ = h x₂ y₂ z₂ := by
  subst ha hb hc
  rw [eq_of_heq hx, eq_of_heq hy, eq_of_heq hz]

private theorem splitEval_coassoc_term {M : Type*}
    (h : ∀ {a b c : ℕ}, ChordDiagram a → ChordDiagram b → ChordDiagram c → M)
    {k : ℕ} (p : PerfectMatching (Fin (2 * k))) (P : SplitThree p) :
    let SL := (splitThreeLeftEquiv p).symm P
    let SR := (splitThreeRightEquiv p).symm P
    h (ChordDiagram.mk (restrictMatching (restrictMatching p SL.1.1 SL.1.2) SL.2.1 SL.2.2))
      (ChordDiagram.mk (restrictMatching (restrictMatching p SL.1.1 SL.1.2)
        SL.2.1ᶜ (splitCompl_inv SL.2.2)))
      (ChordDiagram.mk (restrictMatching p SL.1.1ᶜ (splitCompl_inv SL.1.2))) =
    h (ChordDiagram.mk (restrictMatching p SR.1.1 SR.1.2))
      (ChordDiagram.mk (restrictMatching (restrictMatching p SR.1.1ᶜ (splitCompl_inv SR.1.2))
        SR.2.1 SR.2.2))
      (ChordDiagram.mk (restrictMatching (restrictMatching p SR.1.1ᶜ (splitCompl_inv SR.1.2))
        SR.2.1ᶜ (splitCompl_inv SR.2.2))) := by
  intro SL SR
  let A := P.1.1
  let B := P.1.2
  let C := (A ∪ B)ᶜ
  have hA : ∀ x, p.val x ∈ A ↔ x ∈ A := P.2.1
  have hB : ∀ x, p.val x ∈ B ↔ x ∈ B := P.2.2.1
  have hAB : Disjoint A B := P.2.2.2
  have hC : ∀ x, p.val x ∈ C ↔ x ∈ C := splitCompl_inv (splitThree_union_inv P)
  have hSLeq : SL.1.1 = A ∪ B := splitThreeLeftEquiv_symm_fst p P
  have hSLcompl : SL.1.1ᶜ = C := congrArg compl hSLeq
  have hSReq : SR.1.1 = A := splitThreeRightEquiv_symm_fst p P
  obtain ⟨hc1L, h1L⟩ := restrictMatching_restrictMatching p SL.1.1 SL.1.2 SL.2.1 SL.2.2 A hA
    (hSLeq.symm ▸ Finset.subset_union_left) fun i ↦ splitThreeLeftEquiv_symm_snd p P i
  obtain ⟨hc2L, h2L⟩ := restrictMatching_restrictMatching p SL.1.1 SL.1.2 SL.2.1ᶜ
    (splitCompl_inv SL.2.2) B hB (hSLeq.symm ▸ Finset.subset_union_right) fun i ↦ by
      rw [Finset.mem_compl, splitThreeLeftEquiv_symm_snd p P i]
      have hmem : (restrictEquiv p SL.1.1 SL.1.2 i).1 ∈ A ∪ B :=
        hSLeq ▸ (restrictEquiv p SL.1.1 SL.1.2 i).2
      rw [Finset.mem_union] at hmem
      constructor
      · intro hnotA
        rcases hmem with hmemA | hmemB
        · exact absurd hmemA hnotA
        · exact hmemB
      · intro hmemB
        exact Finset.disjoint_right.mp hAB hmemB
  have hc3L : SL.1.1ᶜ.card / 2 = C.card / 2 := congrArg (· / 2) (congrArg Finset.card hSLcompl)
  have h3L := restrictChord_set_heq p (splitCompl_inv SL.1.2) hC hSLcompl
  have hc1R : SR.1.1.card / 2 = A.card / 2 := congrArg (· / 2) (congrArg Finset.card hSReq)
  have h1R := restrictChord_set_heq p SR.1.2 hA hSReq
  obtain ⟨hc2R, h2R⟩ := restrictMatching_restrictMatching p SR.1.1ᶜ (splitCompl_inv SR.1.2)
    SR.2.1 SR.2.2 B hB
    (fun x hxB ↦ Finset.mem_compl.mpr (hSReq.symm ▸ Finset.disjoint_right.mp hAB hxB))
    fun i ↦ splitThreeRightEquiv_symm_snd p P i
  obtain ⟨hc3R, h3R⟩ := restrictMatching_restrictMatching p SR.1.1ᶜ (splitCompl_inv SR.1.2)
    SR.2.1ᶜ (splitCompl_inv SR.2.2) C hC
    (fun x hxC ↦ Finset.mem_compl.mpr (fun hxA ↦
      (Finset.mem_compl.mp hxC) (Finset.mem_union_left B (hSReq ▸ hxA))))
    fun i ↦ by
      rw [Finset.mem_compl, splitThreeRightEquiv_symm_snd p P i]
      have hmem : (restrictEquiv p SR.1.1ᶜ (splitCompl_inv SR.1.2) i).1 ∉ A :=
        hSReq ▸ Finset.mem_compl.mp (restrictEquiv p SR.1.1ᶜ (splitCompl_inv SR.1.2) i).2
      simp only [C, Finset.mem_compl, Finset.mem_union]
      tauto
  exact (h3_heq h hc1L hc2L hc3L h1L h2L h3L).trans
    (h3_heq h hc1R hc2R hc3R h1R h2R h3R).symm

/-- Coassociativity of `splitEval`: iterating chord-subset splitting on the left component equals
iterating chord-subset splitting on the right component. -/
theorem splitEval_coassoc {M : Type*} [AddCommGroup M]
    (h : ∀ {a b c : ℕ}, ChordDiagram a → ChordDiagram b → ChordDiagram c → M)
    {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    ∑ S : SplitSet p, splitEval (fun {_ _} c₁ c₂ ↦
        h c₁ c₂ (ChordDiagram.mk (restrictMatching p S.1ᶜ (splitCompl_inv S.2))))
      (restrictMatching p S.1 S.2) =
    ∑ U : SplitSet p, splitEval (fun {_ _} c₂ c₃ ↦
        h (ChordDiagram.mk (restrictMatching p U.1 U.2)) c₂ c₃)
      (restrictMatching p U.1ᶜ (splitCompl_inv U.2)) := by
  simp_rw [splitEval_def]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  rw [← (Fintype.sum_equiv (splitThreeLeftEquiv p).symm _ _ fun _ ↦ rfl)]
  rw [← (Fintype.sum_equiv (splitThreeRightEquiv p).symm _ _ fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun P _ ↦ splitEval_coassoc_term h p P

end KnotTheory.Vassiliev
