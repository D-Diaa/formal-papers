/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowTangleTransfer

import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowSegmentGlue
import Mathlib.GroupTheory.Perm.Basic

/-!
# Reidemeister I and II Invariance of the Arrow Polynomial

This module proves invariance of `PaperLib.KnotTheory.Virtual.arrowPoly` under Reidemeister I
(`Ω₁`: isolated crossing insertion/removal) and Reidemeister II (`Ω₂`: opposite-sign bigon
insertion/removal) moves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
and evaluates `arrowPoly` on `1`-crossing unknot diagrams.

## Main results

* `PaperLib.KnotTheory.Virtual.arrowPoly_omega1`: invariance under isolated crossing insertion.
* `PaperLib.KnotTheory.Virtual.arrowPoly_unknot`: normalization on `1`-crossing unknot diagrams.
* `PaperLib.KnotTheory.Virtual.arrowPoly_omega2`: invariance under opposite-sign bigon insertion.

## References

* H. A. Dye and L. H. Kauffman, *Virtual crossing number and the arrow polynomial*, J. Knot Theory
  Ramifications **18** (2009), no. 10, 1335–1356.
* Y. Miyazawa, *A multi-variable polynomial invariant for virtual knots and links*, J. Knot Theory
  Ramifications **17** (2008), no. 11, 1311–1326.
* L. H. Kauffman, *State models and the Jones polynomial*, Topology **26** (1987), no. 3, 395–407.

## Tags

virtual knot, Gauss diagram, arrow polynomial, Reidemeister I, Reidemeister II
-/

public section

namespace PaperLib.KnotTheory.Virtual

open _root_.KnotTheory _root_.KnotTheory.Virtual

/-! ### Part 1: `Ω₁` Model and Invariance -/

section OmegaOne

private abbrev V1 := (Unit × Bool × Bool) ⊕ (Fin 1 × Bool)

private abbrev B1 := Fin 1 × Bool

private def alpha1Fun (s σ : Bool) : V1 ⊕ B1 → V1 ⊕ B1
  | Sum.inl (Sum.inl ((), ih, d)) => Sum.inl (Sum.inl ((), !ih, if σ == s then !d else d))
  | Sum.inl (Sum.inr b) => Sum.inr b
  | Sum.inr b => Sum.inl (Sum.inr b)

private def alpha1 (s σ : Bool) : Equiv.Perm (V1 ⊕ B1) where
  toFun := alpha1Fun s σ
  invFun := alpha1Fun s σ
  left_inv := by intro x; revert s σ x; decide
  right_inv := by intro x; revert s σ x; decide

private def beta1Fun (e : Bool) : V1 → V1
  | Sum.inr (0, false) => Sum.inl ((), !e, false)
  | Sum.inr (0, true) => Sum.inl ((), e, true)
  | Sum.inl ((), ih, true) =>
      if ih == !e then Sum.inl ((), e, false) else Sum.inr (0, true)
  | Sum.inl ((), ih, false) =>
      if ih == e then Sum.inl ((), !e, true) else Sum.inr (0, false)

private def beta1 (e : Bool) : Equiv.Perm V1 where
  toFun := beta1Fun e
  invFun := beta1Fun e
  left_inv := by intro x; revert e x; decide
  right_inv := by intro x; revert e x; decide

private def weight1 (s σ : Bool) : V1 → ℤ
  | Sum.inl ((), ih, d) =>
      if σ == s then 0
      else (if ih then 1 else -1) * (if s then 1 else -1) * (if d then -1 else 1)
  | Sum.inr _ => 0

private def step1 (s e σ : Bool) : V1 ⊕ B1 → V1 ⊕ B1
  | Sum.inl v => alpha1Fun s σ (Sum.inl (beta1Fun e v))
  | Sum.inr b => alpha1Fun s σ (Sum.inr b)

private lemma retStep_1 (s e σ : Bool) (z : V1 ⊕ B1) :
    retStep (alpha1 s σ) (beta1 e) z = step1 s e σ z := by
  rw [retStep_def]
  rcases z with ((⟨⟨⟩, ih, d⟩ | ⟨i, d⟩) | ⟨i, d⟩)
  · cases ih <;> cases d <;> cases e <;> rfl
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    cases d <;> cases e <;> rfl
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    cases d <;> rfl

private lemma omega1_ret_check :
    ∀ s e σ : Bool, ∀ b : B1,
      let res := findRetLocal (0, false) (step1 s e σ) 8 1 (Sum.inr b)
      1 ≤ res.1 ∧
      (((List.range (res.1 - 1)).map (· + 1)).all
        fun j ↦ ((step1 s e σ)^[j] (Sum.inr b)).isLeft) = true ∧
      (step1 s e σ)^[res.1] (Sum.inr b) = Sum.inr res.2 ∧
      retTarget (0, false) (step1 s e σ) b = (b.1, !b.2) ∧
      retSum (0, false) (step1 s e σ) (weight1 s σ) b = 0 := by
  decide

private lemma omega1_closed_cusp_check :
    ∀ s e σ : Bool, σ ≠ s → ∀ v : V1,
      ∃ j ∈ List.range 8, ((step1 s e σ)^[j] (Sum.inl v)).isRight = true := by
  decide

private lemma omega1_closed_loop_check :
    ∀ s e : Bool,
      let v₀ : V1 := Sum.inl ((), false, e)
      (step1 s e s)^[1] (Sum.inl v₀) = Sum.inl v₀ ∧
      (((List.range 1).map fun j ↦ (step1 s e s)^[j] (Sum.inl v₀)).all
        fun z ↦ z.isLeft) = true ∧
      listNodupBool ((List.range 1).map fun j ↦ (step1 s e s)^[j] (Sum.inl v₀)) = true ∧
      (((List.range 1).map fun j ↦ (step1 s e s)^[j] (Sum.inl v₀)).map
        (Sum.elim (weight1 s s) (0 : B1 → ℤ))).sum = 0 ∧
      (∀ v : V1,
        ((List.range 1).map fun j ↦ (step1 s e s)^[j] (Sum.inl v₀)).elem (Sum.inl v) = true ∨
        ((List.range 1).map fun j ↦ (step1 s e s)^[j] (Sum.inl v₀)).elem
          (Sum.inl (beta1Fun e v)) = true ∨
        ∃ j ∈ List.range 8, ((step1 s e s)^[j] (Sum.inl v)).isRight = true) := by
  decide

private lemma weight1_anti (s σ : Bool) (z : V1 ⊕ B1) :
    Sum.elim (weight1 s σ) (0 : B1 → ℤ) (alpha1 s σ z) =
      -Sum.elim (weight1 s σ) (0 : B1 → ℤ) z := by
  revert s σ z; decide

private lemma negThreePow_mul_omega1_factor (s : Bool) :
    negThreePow (if s then 1 else -1) *
      ((aBool true * (if true == s then arrowLoopVal else 1)) +
        (aBool false * (if false == s then arrowLoopVal else 1))) = 1 := by
  cases s
  · simp only [↓reduceIte, Bool.false_eq_true, aBool_def,
      beq_false_of_ne Bool.false_ne_true.symm, beq_self_eq_true, negThreePow_neg_one,
      arrowLoopVal_eq_sq]
    calc
      -(arrowA ^ 3) * (arrowA * 1 + arrowAInv * -(arrowA ^ 2 + arrowAInv ^ 2))
        = -(arrowA ^ 3 * arrowA) +
            arrowA ^ 2 * (arrowA * arrowAInv) * (arrowA ^ 2 + arrowAInv ^ 2) := by ring
      _ = -(arrowA ^ 3 * arrowA) + arrowA ^ 2 * (arrowA ^ 2 + arrowAInv ^ 2) := by
            rw [arrowA_mul_arrowAInv, mul_one]
      _ = (arrowA * arrowAInv) ^ 2 := by ring
      _ = 1 := by rw [arrowA_mul_arrowAInv, one_pow]
  · simp only [↓reduceIte, aBool_def, beq_self_eq_true,
      beq_false_of_ne Bool.false_ne_true, negThreePow_one, arrowLoopVal_eq_sq]
    calc
      -(arrowAInv ^ 3) * (arrowA * -(arrowA ^ 2 + arrowAInv ^ 2) + arrowAInv * 1)
        = arrowAInv ^ 2 * (arrowA * arrowAInv) * (arrowA ^ 2 + arrowAInv ^ 2) -
            arrowAInv ^ 3 * arrowAInv := by ring
      _ = arrowAInv ^ 2 * (arrowA ^ 2 + arrowAInv ^ 2) - arrowAInv ^ 3 * arrowAInv := by
            rw [arrowA_mul_arrowAInv, mul_one]
      _ = (arrowA * arrowAInv) ^ 2 := by ring
      _ = 1 := by rw [arrowA_mul_arrowAInv, one_pow]

private lemma arrowPoly_omega1_scaled {a : GaussArrow 1} {D₀ : GaussDiagram 1}
    (hD₀ : D₀.IsWellFormed) (h₁ : IsIsolatedArrow a D₀)
    (seg : Fin 1 → ℕ × ℕ) (hseg : ∀ i : Fin 1, (seg i).1 < (seg i).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin 1, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hin : ∀ ih : Bool, (seg 0).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg 0).2) :
    arrowPoly (insert a D₀) = arrowPoly D₀ := by
  classical
  have ⟨ha_notMem, _, ha_pos_ne, _⟩ := h₁
  -- Step 1: Isolate `{a}` inside `seg 0` and transport the local half-edge set to `V1`.
  have hdisj_seg :
      ∀ i j : Fin 1, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2 :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  let Lset : GaussDiagram 1 := {a}
  have hL : Lset.IsWellFormed := by
    rw [GaussDiagram.isWellFormed_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hx, GaussArrow.isNonDegenerate_iff]
      intro hp; exact ha_pos_ne (congrArg Prod.snd hp)
    · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
      exact (hxy rfl).elim
  have hD : (Lset ∪ D₀).IsWellFormed := by
    rw [Finset.singleton_union]; exact isWellFormed_insert_isolated hD₀ h₁
  have hinside : ∀ x ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin 1, (seg i).1 < endptPos (x, ih) ∧ endptPos (x, ih) < (seg i).2 := fun x hx ih ↦ by
    rw [Finset.mem_singleton.mp hx]; exact ⟨0, hin ih⟩
  have hdisj_LD : Disjoint Lset D₀ := disjoint_of_inside_avoids seg hseg hav hinside
  have hLne : Lset.Nonempty := ⟨a, Finset.mem_singleton_self a⟩
  let aL : ↥Lset := ⟨a, Finset.mem_singleton_self a⟩
  have haL_uniq : ∀ x : ↥Lset, x = aL := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)
  let e : (↥Lset × Bool × Bool) ⊕ (Fin 1 × Bool) ≃ V1 :=
    { toFun := Sum.elim (fun p ↦ Sum.inl ((), p.2)) Sum.inr
      invFun := Sum.elim (fun p ↦ Sum.inl (aL, p.2)) Sum.inr
      left_inv := by
        rintro (⟨x, ih, d⟩ | ⟨i, d⟩)
        · simp [haL_uniq x]
        · rfl
      right_inv := by rintro (⟨⟨⟩, ih, d⟩ | ⟨i, d⟩) <;> rfl }
  -- Step 2: Identify the local segment adjacency `locBeta` with the finite model `beta1 eord`.
  let eord := decide (a.tailPos < a.headPos)
  have heord_lt : if eord then endptPos (a, false) < endptPos (a, true)
      else endptPos (a, true) < endptPos (a, false) := by
    dsimp only [eord]
    by_cases hlt : a.tailPos < a.headPos
    · simp [hlt, endptPos_def]
    · have hgt : a.headPos < a.tailPos := lt_of_le_of_ne (Nat.le_of_not_lt hlt) ha_pos_ne.symm
      simp [hlt, endptPos_def, hgt]
  let u₁ : ↥Lset × Bool := if eord then (aL, false) else (aL, true)
  let u₂ : ↥Lset × Bool := if eord then (aL, true) else (aL, false)
  have hu_lt : (seg 0).1 < endptPos (u₁.1.1, u₁.2) ∧
      endptPos (u₁.1.1, u₁.2) < endptPos (u₂.1.1, u₂.2) ∧
      endptPos (u₂.1.1, u₂.2) < (seg 0).2 := by
    cases h : eord <;>
      simp only [u₁, u₂, h, ↓reduceIte, Bool.false_eq_true] at heord_lt ⊢
    · exact ⟨(hin true).1, heord_lt, (hin false).2⟩
    · exact ⟨(hin false).1, heord_lt, (hin true).2⟩
  have honly : ∀ p : ↥Lset × Bool, (seg 0).1 < endptPos (p.1.1, p.2) →
      endptPos (p.1.1, p.2) < (seg 0).2 → p = u₁ ∨ p = u₂ := fun ⟨x, ih⟩ _ _ ↦ by
    have hx := haL_uniq x
    cases ih <;> cases h : eord <;> simp [u₁, u₂, hx, h]
  have hβ_two := locBeta_two_pts_seg seg hL hseg hdisj_seg hinside 0 u₁ u₂
    hu_lt.1 hu_lt.2.1 hu_lt.2.2 honly
  have hβ_eq : ∀ v, e (locBeta seg hL hseg hdisj_seg hinside v) = beta1 eord (e v) := by
    rcases hβ_two with ⟨h1, h2, h3, h4, h5, h6⟩
    rintro (⟨x, ih, d⟩ | ⟨i, d⟩)
    · have hx := haL_uniq x; subst hx
      cases ih <;> cases d <;> cases h : eord <;>
        simp only [u₁, u₂, h, ↓reduceIte, Bool.false_eq_true] at h1 h2 h3 h4 h5 h6
      all_goals first
        | rw [h2]; simp [e, beta1, beta1Fun]
        | rw [h3]; simp [e, beta1, beta1Fun]
        | rw [h5]; simp [e, beta1, beta1Fun]
        | rw [h6]; simp [e, beta1, beta1Fun]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      cases d <;> cases h : eord <;>
        simp only [u₁, u₂, h, ↓reduceIte, Bool.false_eq_true] at h1 h4
      · rw [h1]; simp [e, beta1, beta1Fun]
      · rw [h1]; simp [e, beta1, beta1Fun]
      · rw [h4]; simp [e, beta1, beta1Fun]
      · rw [h4]; simp [e, beta1, beta1Fun]
  -- Step 3: Evaluate each smoothing state by factoring through the 2-port local tangle.
  have hterm_val : ∀ (bval : Bool) (σ₀ : D₀ → Bool),
      let σ : ↥(Lset ∪ D₀) → Bool := fun x ↦
        if hx : x.1 ∈ Lset then bval else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
      arrowStateTerm hD σ =
        MvPolynomial.C (aBool bval * (if bval == a.isPositive then arrowLoopVal else 1)) *
          arrowStateTerm hD₀ σ₀ := by
    intro bval σ₀ σ
    have hfac := arrowStateTerm_segment_factor hD₀ hL hD hLne seg hseg hdisj_seg hav hinside
      (fun _ ↦ bval) σ₀
    have hσ_eq : σ = fun x ↦
        if hx : x.1 ∈ Lset then (fun _ : Lset ↦ bval) ⟨x.1, hx⟩
        else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ := rfl
    rw [← hσ_eq] at hfac
    have hα_eq : ∀ z, Equiv.sumCongr e (Equiv.refl B1) (localAlpha Lset 1 (fun _ ↦ bval) z) =
        alpha1 a.isPositive bval (Equiv.sumCongr e (Equiv.refl B1) z) := by
      rintro ((⟨x, ih, d⟩ | ⟨i, d⟩) | ⟨i, d⟩)
      · have hx := haL_uniq x; subst hx
        simp [localAlpha_inl_inl, diagramAlpha_apply, alpha1, alpha1Fun, e, aL]
      · simp [alpha1, alpha1Fun, e]
      · simp [alpha1, alpha1Fun, e]
    have hw_eq : ∀ v, weight1 a.isPositive bval (e v) =
        localWeight Lset 1 (fun _ ↦ bval) v := by
      rintro (⟨x, ih, d⟩ | ⟨i, d⟩)
      · have hx := haL_uniq x; subst hx
        simp [e, weight1, aL, GaussArrow.signInt_def]
      · simp [e, weight1]
    have hret := retBdry_bdryWeight_of_equiv e
      (localAlpha_involutive Lset 1 (fun _ ↦ bval))
      (locBeta_involutive seg hL hseg hdisj_seg hinside)
      (fun z ↦ (alpha1 a.isPositive bval).left_inv z) (fun v ↦ (beta1 eord).left_inv v)
      hα_eq hβ_eq hw_eq (step1 a.isPositive eord bval) (retStep_1 a.isPositive eord bval) (0, false)
      (fun b ↦ ⟨(omega1_ret_check a.isPositive eord bval b).1,
        (omega1_ret_check a.isPositive eord bval b).2.1,
        (omega1_ret_check a.isPositive eord bval b).2.2.1⟩)
    have hret_empty : retBdry (localAlpha Lset 1 (fun _ ↦ bval))
        (locBeta seg hL hseg hdisj_seg hinside)
        (localAlpha_involutive Lset 1 (fun _ ↦ bval))
        (locBeta_involutive seg hL hseg hdisj_seg hinside) =
        retBdry (emptyTangleAlpha 1) 1 (emptyTangleAlpha_involutive 1) (fun x ↦ x.elim) := by
      rw [hret.1]
      refine Equiv.ext fun b ↦ ?_
      rw [hret.2.2.1 b, retBdry_emptyTangle 1 b]
      exact (omega1_ret_check a.isPositive eord bval b).2.2.2.1
    have hbw_empty : bdryWeight (localAlpha Lset 1 (fun _ ↦ bval))
        (locBeta seg hL hseg hdisj_seg hinside) (localWeight Lset 1 (fun _ ↦ bval)) =
        bdryWeight (emptyTangleAlpha 1) 1 (0 : Empty → ℤ) := by
      rw [hret.2.1]
      funext b
      rw [hret.2.2.2 b, bdryWeight_emptyTangle 1 b]
      exact (omega1_ret_check a.isPositive eord bval b).2.2.2.2
    have hcp : closedPart (localAlpha Lset 1 (fun _ ↦ bval))
        (locBeta seg hL hseg hdisj_seg hinside) (localWeight Lset 1 (fun _ ↦ bval)) =
        if bval == a.isPositive then MvPolynomial.C arrowLoopVal else 1 := by
      rw [closedPart_congr_equiv e hα_eq hβ_eq hw_eq]
      by_cases hb : bval = a.isPositive
      · subst hb
        simp only [beq_self_eq_true, ↓reduceIte]
        have hlc := omega1_closed_loop_check a.isPositive eord
        exact closedPart_eq_arrowLoopVal_of_cycle
          (fun z ↦ (alpha1 a.isPositive a.isPositive).left_inv z)
          (fun v ↦ (beta1 eord).left_inv v)
          (weight1_anti a.isPositive a.isPositive)
          (step1 a.isPositive eord a.isPositive) (retStep_1 a.isPositive eord a.isPositive)
          (Sum.inl ((), false, eord)) 1 le_rfl hlc.1 hlc.2.1
          (nodup_of_listNodupBool hlc.2.2.1) hlc.2.2.2.1
          fun v ↦ by
            rcases hlc.2.2.2.2 v with h | h | h
            · exact Or.inl (List.mem_of_elem_eq_true h)
            · exact Or.inr (Or.inl (List.mem_of_elem_eq_true h))
            · exact Or.inr (Or.inr h)
      · have hne : (bval == a.isPositive) = false := beq_false_of_ne hb
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact closedPart_eq_one_of_bdry_range _ (step1 a.isPositive eord bval)
          (retStep_1 a.isPositive eord bval) 8 (omega1_closed_cusp_check a.isPositive eord bval hb)
    have hprod_L : (∏ _ : Lset, if bval then arrowA else arrowAInv) = aBool bval := by
      rw [Finset.prod_eq_single_of_mem aL (Finset.mem_univ aL) fun x _ hx ↦ (hx (haL_uniq x)).elim]
      exact (aBool_def bval).symm
    have hglue := loopTerm_empty_glue_ext hD₀ seg hseg hdisj_seg hav σ₀
    rw [hfac, hprod_L, hcp, hret_empty, hbw_empty]
    have hmul_c : (MvPolynomial.C (aBool bval) : ArrowPolyRing) *
        (if bval == a.isPositive then MvPolynomial.C arrowLoopVal else 1) =
        MvPolynomial.C (aBool bval * (if bval == a.isPositive then arrowLoopVal else 1)) := by
      by_cases hb : bval == a.isPositive <;> simp [hb, map_mul]
    calc
      MvPolynomial.C (aBool bval) *
          (if bval == a.isPositive then MvPolynomial.C arrowLoopVal else 1) *
          MvPolynomial.C (∏ b : D₀, if σ₀ b then arrowA else arrowAInv) *
          closedPart (extAlpha D₀ 1 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav) (extWeight D₀ 1 σ₀) *
          loopTerm _ _ _
        = MvPolynomial.C (aBool bval * (if bval == a.isPositive then arrowLoopVal else 1)) *
            (MvPolynomial.C (∏ b : D₀, if σ₀ b then arrowA else arrowAInv) *
              (closedPart (extAlpha D₀ 1 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav)
                (extWeight D₀ 1 σ₀) * loopTerm _ _ _)) := by
            rw [← hmul_c]; ring
      _ = MvPolynomial.C (aBool bval * (if bval == a.isPositive then arrowLoopVal else 1)) *
            arrowStateTerm hD₀ σ₀ := by
            rw [← hglue, arrowStateTerm_def]
  -- Step 4: Sum over the two local smoothing states of `a`.
  have hsum_eq : (∑ σ : ↥(Lset ∪ D₀) → Bool, arrowStateTerm hD σ) =
      MvPolynomial.C ((aBool true * (if true == a.isPositive then arrowLoopVal else 1)) +
        (aBool false * (if false == a.isPositive then arrowLoopVal else 1))) *
        ∑ σ₀ : D₀ → Bool, arrowStateTerm hD₀ σ₀ := by
    rw [sum_union_factor hdisj_LD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
    let eB : (Lset → Bool) ≃ Bool :=
      { toFun := fun f ↦ f aL
        invFun := fun b _ ↦ b
        left_inv := fun f ↦ funext fun x ↦ by rw [haL_uniq x]
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv eB _ (fun b ↦ arrowStateTerm hD fun x ↦
        if hx : x.1 ∈ Lset then b else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
      fun f ↦ by
        congr 1; funext x; by_cases hx : x.1 ∈ Lset
        · simp [hx, haL_uniq ⟨x.1, hx⟩, eB]
        · simp [hx]]
    rw [Fintype.sum_bool, hterm_val true σ₀, hterm_val false σ₀, ← add_mul, map_add]
  -- Step 5: Cancel the local state-sum factor against the writhe shift from inserting `a`.
  have hwr : diagramWrithe (Lset ∪ D₀) = a.signInt + diagramWrithe D₀ := by
    rw [Finset.singleton_union, diagramWrithe_def, Finset.sum_insert ha_notMem, diagramWrithe_def]
  have hcancel : negThreePow a.signInt *
      ((aBool true * (if true == a.isPositive then arrowLoopVal else 1)) +
        (aBool false * (if false == a.isPositive then arrowLoopVal else 1))) = 1 := by
    rw [GaussArrow.signInt_def]
    exact negThreePow_mul_omega1_factor a.isPositive
  rw [arrowPoly_of_isWellFormed hD₀, ← Finset.singleton_union, arrowPoly_of_isWellFormed hD,
    hwr, negThreePow_add, hsum_eq, map_mul]
  calc
    MvPolynomial.C (negThreePow a.signInt) * MvPolynomial.C (negThreePow (diagramWrithe D₀)) *
        (MvPolynomial.C ((aBool true * (if true == a.isPositive then arrowLoopVal else 1)) +
          (aBool false * (if false == a.isPositive then arrowLoopVal else 1))) *
          ∑ σ₀ : D₀ → Bool, arrowStateTerm hD₀ σ₀)
      = MvPolynomial.C (negThreePow a.signInt *
          ((aBool true * (if true == a.isPositive then arrowLoopVal else 1)) +
            (aBool false * (if false == a.isPositive then arrowLoopVal else 1)))) *
          (MvPolynomial.C (negThreePow (diagramWrithe D₀)) *
            ∑ σ₀ : D₀ → Bool, arrowStateTerm hD₀ σ₀) := by
          rw [map_mul]; ring
    _ = MvPolynomial.C (negThreePow (diagramWrithe D₀)) *
          ∑ σ₀ : D₀ → Bool, arrowStateTerm hD₀ σ₀ := by
          rw [hcancel, map_one, one_mul]

private lemma avoidsSegment_reparam_scale3 {x : GaussArrow 1} {c : Fin 1} {p q l r : ℕ}
    (hav : AvoidsSegment x c p q) (hl : 3 * min p q + 1 ≤ min l r)
    (hr : max l r ≤ 3 * max p q + 3) :
    AvoidsSegment (x.reparam scale3) c l r := by
  have ht := hav.1 (Subsingleton.elim _ _)
  have hh := hav.2 (Subsingleton.elim _ _)
  rw [avoidsSegment_iff]
  simp only [GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam, scale3_apply]
  exact ⟨fun _ ↦ by rcases ht with _ | _ <;> omega,
    fun _ ↦ by rcases hh with _ | _ <;> omega⟩

private lemma isIsolatedArrow_reparam_scale3 {a : GaussArrow 1} {D₀ : GaussDiagram 1}
    (h₁ : IsIsolatedArrow a D₀) :
    IsIsolatedArrow (a.reparam scale3) (reparamDiagram scale3 D₀) := by
  rcases h₁ with ⟨ha, _, hne, hav⟩
  refine ⟨?_, Subsingleton.elim _ _, ?_, fun b hb ↦ ?_⟩
  · rw [reparamDiagram_def, Finset.mem_image]
    rintro ⟨x, hx, hxa⟩
    exact ha ((GaussArrow.reparam_injective (fun i ↦ (strictMono_scale3 i).injective) hxa) ▸ hx)
  · simp only [GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam, scale3_apply]
    omega
  · rw [reparamDiagram_def, Finset.mem_image] at hb
    rcases hb with ⟨x, hx, rfl⟩
    refine avoidsSegment_reparam_scale3 (hav x hx) ?_ ?_ <;>
      simp only [GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam, scale3_apply] <;> omega

/-- Invariance of `arrowPoly` under a Reidemeister I (`Ω₁`) move inserting an isolated crossing
arrow into a `1`-component Gauss diagram. -/
theorem arrowPoly_omega1 {a : GaussArrow 1} {D₀ : GaussDiagram 1} (h₁ : IsIsolatedArrow a D₀) :
    arrowPoly (insert a D₀) = arrowPoly D₀ := by
  by_cases hD₀ : D₀.IsWellFormed
  · let a' := a.reparam scale3
    let D₀' := reparamDiagram scale3 D₀
    have h₁' : IsIsolatedArrow a' D₀' := isIsolatedArrow_reparam_scale3 h₁
    have hD₀' : D₀'.IsWellFormed :=
      (isWellFormed_reparamDiagram_iff (fun i ↦ (strictMono_scale3 i).injective) D₀).mpr hD₀
    let seg : Fin 1 → ℕ × ℕ :=
      fun _ ↦ (3 * min a.tailPos a.headPos + 1, 3 * max a.tailPos a.headPos + 3)
    have hseg : ∀ i : Fin 1, (seg i).1 < (seg i).2 := fun _ ↦ by
      have : min a.tailPos a.headPos ≤ max a.tailPos a.headPos := min_le_max
      dsimp only [seg]; omega
    have hav' : ∀ b ∈ D₀', ∀ i : Fin 1, AvoidsSegment b 0 (seg i).1 (seg i).2 := by
      intro b hb _
      dsimp only [D₀'] at hb
      rw [reparamDiagram_def, Finset.mem_image] at hb
      rcases hb with ⟨x, hx, rfl⟩
      rw [Subsingleton.elim (0 : Fin 1) a.tailComp]
      exact avoidsSegment_reparam_scale3 (h₁.2.2.2 x hx)
        (by dsimp only [seg]; omega) (by dsimp only [seg]; omega)
    have hin' : ∀ ih : Bool, (seg 0).1 < endptPos (a', ih) ∧ endptPos (a', ih) < (seg 0).2 := by
      intro ih
      cases ih <;> simp only [seg, endptPos_def, Bool.false_eq_true, ↓reduceIte,
        GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam, a', scale3_apply] <;>
        omega
    have hrep : reparamDiagram scale3 (insert a D₀) = insert a' D₀' := by
      rw [reparamDiagram_def, Finset.image_insert, ← reparamDiagram_def]
    rw [← arrowPoly_reparamDiagram strictMono_scale3 (insert a D₀),
      ← arrowPoly_reparamDiagram strictMono_scale3 D₀, hrep]
    exact arrowPoly_omega1_scaled hD₀' h₁' seg hseg hav' hin'
  · have hD : ¬(insert a D₀).IsWellFormed := fun h ↦ hD₀ (h.subset (Finset.subset_insert _ _))
    rw [arrowPoly_of_not_isWellFormed hD, arrowPoly_of_not_isWellFormed hD₀]

/-- The arrow polynomial of any `1`-crossing unknot diagram is `1`. -/
theorem arrowPoly_unknot (s : Bool) :
    arrowPoly ({⟨0, 0, 0, 1, s⟩} : GaussDiagram 1) = 1 := by
  have h₁ : IsIsolatedArrow (⟨0, 0, 0, 1, s⟩ : GaussArrow 1) ∅ :=
    ⟨Finset.notMem_empty _, rfl, show (0 : ℕ) ≠ 1 by decide,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  simpa using (arrowPoly_omega1 h₁).trans arrowPoly_empty

end OmegaOne

/-! ### Part 2: `Ω₂` Model and Invariance -/

section OmegaTwo

private abbrev V2 := (Fin 2 × Bool × Bool) ⊕ (Fin 2 × Bool)

private abbrev B2 := Fin 2 × Bool

private def alpha2Fun (σ₀ σ₁ : Bool) : V2 ⊕ B2 → V2 ⊕ B2
  | Sum.inl (Sum.inl (idx, ih, d)) =>
      let pos := match idx with | 0 => true | 1 => false
      let sig := match idx with | 0 => σ₀ | 1 => σ₁
      Sum.inl (Sum.inl (idx, !ih, if sig == pos then !d else d))
  | Sum.inl (Sum.inr b) => Sum.inr b
  | Sum.inr b => Sum.inl (Sum.inr b)

private def alpha2 (σ₀ σ₁ : Bool) : Equiv.Perm (V2 ⊕ B2) where
  toFun := alpha2Fun σ₀ σ₁
  invFun := alpha2Fun σ₀ σ₁
  left_inv := by intro x; revert σ₀ σ₁ x; decide
  right_inv := by intro x; revert σ₀ σ₁ x; decide

private lemma alpha2_inv (σ₀ σ₁ : Bool) (z : V2 ⊕ B2) : alpha2 σ₀ σ₁ (alpha2 σ₀ σ₁ z) = z :=
  (alpha2 σ₀ σ₁).left_inv z

private def beta2Fun (e₁ e₂ : Bool) : V2 → V2
  | Sum.inr (0, false) => Sum.inl (if e₁ then 0 else 1, false, false)
  | Sum.inr (0, true) => Sum.inl (if e₁ then 1 else 0, false, true)
  | Sum.inr (1, false) => Sum.inl (if e₂ then 0 else 1, true, false)
  | Sum.inr (1, true) => Sum.inl (if e₂ then 1 else 0, true, true)
  | Sum.inl (0, false, false) =>
      if e₁ then Sum.inr (0, false) else Sum.inl (1, false, true)
  | Sum.inl (1, false, false) =>
      if e₁ then Sum.inl (0, false, true) else Sum.inr (0, false)
  | Sum.inl (0, false, true) =>
      if e₁ then Sum.inl (1, false, false) else Sum.inr (0, true)
  | Sum.inl (1, false, true) =>
      if e₁ then Sum.inr (0, true) else Sum.inl (0, false, false)
  | Sum.inl (0, true, false) =>
      if e₂ then Sum.inr (1, false) else Sum.inl (1, true, true)
  | Sum.inl (1, true, false) =>
      if e₂ then Sum.inl (0, true, true) else Sum.inr (1, false)
  | Sum.inl (0, true, true) =>
      if e₂ then Sum.inl (1, true, false) else Sum.inr (1, true)
  | Sum.inl (1, true, true) =>
      if e₂ then Sum.inr (1, true) else Sum.inl (0, true, false)

private def beta2 (e₁ e₂ : Bool) : Equiv.Perm V2 where
  toFun := beta2Fun e₁ e₂
  invFun := beta2Fun e₁ e₂
  left_inv := by intro x; revert e₁ e₂ x; decide
  right_inv := by intro x; revert e₁ e₂ x; decide

private lemma beta2_inv (e₁ e₂ : Bool) (v : V2) : beta2 e₁ e₂ (beta2 e₁ e₂ v) = v :=
  (beta2 e₁ e₂).left_inv v

private def weight2 (σ₀ σ₁ : Bool) : V2 → ℤ
  | Sum.inl (idx, ih, d) =>
      let pos := match idx with | 0 => true | 1 => false
      let sig := match idx with | 0 => σ₀ | 1 => σ₁
      if sig == pos then 0
      else (if ih then 1 else -1) * (if pos then 1 else -1) * (if d then -1 else 1)
  | Sum.inr _ => 0

private def step2 (e₁ e₂ σ₀ σ₁ : Bool) : V2 ⊕ B2 → V2 ⊕ B2
  | Sum.inl v => alpha2Fun σ₀ σ₁ (Sum.inl (beta2Fun e₁ e₂ v))
  | Sum.inr b => alpha2Fun σ₀ σ₁ (Sum.inr b)

private lemma retStep_2 (e₁ e₂ σ₀ σ₁ : Bool) (z : V2 ⊕ B2) :
    retStep (alpha2 σ₀ σ₁) (beta2 e₁ e₂) z = step2 e₁ e₂ σ₀ σ₁ z := by
  rw [retStep_def]
  rcases z with ((⟨idx, ih, d⟩ | ⟨i, d⟩) | ⟨i, d⟩)
  · obtain rfl | rfl : idx = 0 ∨ idx = 1 := by fin_cases idx <;> simp
    all_goals cases ih <;> cases d <;> cases e₁ <;> cases e₂ <;> rfl
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    all_goals cases d <;> cases e₁ <;> cases e₂ <;> rfl
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    all_goals cases d <;> rfl

private lemma omega2_ret_check :
    ∀ e₁ e₂ σ₀ σ₁ : Bool, ∀ b : B2,
      let res := findRetLocal (0, false) (step2 e₁ e₂ σ₀ σ₁) 8 1 (Sum.inr b)
      1 ≤ res.1 ∧
      (((List.range (res.1 - 1)).map (· + 1)).all
        fun j ↦ ((step2 e₁ e₂ σ₀ σ₁)^[j] (Sum.inr b)).isLeft) = true ∧
      (step2 e₁ e₂ σ₀ σ₁)^[res.1] (Sum.inr b) = Sum.inr res.2 := by
  decide

private lemma omega2_ret_surviving_check :
    ∀ e₁ e₂ : Bool, ∀ b : B2,
      let s := (e₁ == e₂)
      retTarget (0, false) (step2 e₁ e₂ s (!s)) b = (b.1, !b.2) ∧
      retSum (0, false) (step2 e₁ e₂ s (!s)) (weight2 s (!s)) b = 0 := by
  decide

private lemma omega2_ret_cancel_check :
    ∀ e₁ e₂ : Bool, ∀ b : B2,
      let s := (e₁ == e₂)
      retTarget (0, false) (step2 e₁ e₂ (!s) s) b =
        retTarget (0, false) (step2 e₁ e₂ false false) b ∧
      retSum (0, false) (step2 e₁ e₂ (!s) s) (weight2 (!s) s) b =
        retSum (0, false) (step2 e₁ e₂ false false) (weight2 false false) b ∧
      retTarget (0, false) (step2 e₁ e₂ true true) b =
        retTarget (0, false) (step2 e₁ e₂ false false) b ∧
      retSum (0, false) (step2 e₁ e₂ true true) (weight2 true true) b =
        retSum (0, false) (step2 e₁ e₂ false false) (weight2 false false) b := by
  decide

private lemma omega2_closed_bdry_check :
    ∀ e₁ e₂ σ₀ σ₁ : Bool, (σ₀, σ₁) ≠ (!(e₁ == e₂), e₁ == e₂) → ∀ v : V2,
      ∃ j ∈ List.range 8, ((step2 e₁ e₂ σ₀ σ₁)^[j] (Sum.inl v)).isRight = true := by
  decide

private lemma omega2_closed_loop_check :
    ∀ e₁ e₂ : Bool,
      let s := (e₁ == e₂)
      let v₀ : V2 := Sum.inl (0, false, e₁)
      (step2 e₁ e₂ (!s) s)^[2] (Sum.inl v₀) = Sum.inl v₀ ∧
      (((List.range 2).map fun j ↦ (step2 e₁ e₂ (!s) s)^[j] (Sum.inl v₀)).all
        fun z ↦ z.isLeft) = true ∧
      listNodupBool ((List.range 2).map fun j ↦ (step2 e₁ e₂ (!s) s)^[j] (Sum.inl v₀)) = true ∧
      (((List.range 2).map fun j ↦ (step2 e₁ e₂ (!s) s)^[j] (Sum.inl v₀)).map
        (Sum.elim (weight2 (!s) s) (0 : B2 → ℤ))).sum = 0 ∧
      (∀ v : V2,
        ((List.range 2).map fun j ↦ (step2 e₁ e₂ (!s) s)^[j] (Sum.inl v₀)).elem
          (Sum.inl v) = true ∨
        ((List.range 2).map fun j ↦ (step2 e₁ e₂ (!s) s)^[j] (Sum.inl v₀)).elem
          (Sum.inl (beta2Fun e₁ e₂ v)) = true ∨
        ∃ j ∈ List.range 8, ((step2 e₁ e₂ (!s) s)^[j] (Sum.inl v)).isRight = true) := by
  decide

private lemma weight2_anti (σ₀ σ₁ : Bool) (z : V2 ⊕ B2) :
    Sum.elim (weight2 σ₀ σ₁) (0 : B2 → ℤ) (alpha2 σ₀ σ₁ z) =
      -Sum.elim (weight2 σ₀ σ₁) (0 : B2 → ℤ) z := by
  revert σ₀ σ₁ z; decide

private lemma isWellFormed_omega2_local {aPos aNeg : GaussArrow 1} {D₀ : GaussDiagram 1}
    (h₂ : IsOmega2Pair aPos aNeg D₀) : ({aPos, aNeg} : GaussDiagram 1).IsWellFormed := by
  have ⟨_, _, _, _, _, _, _, _, hds_fn, _⟩ := h₂
  rcases hds_fn (Subsingleton.elim _ _) with ⟨_, _, _⟩
  rw [GaussDiagram.isWellFormed_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (GaussArrow.isNonDegenerate_iff _).mpr fun hp ↦ by
        simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, Prod.mk.injEq] at hp
        omega
    · rw [Finset.mem_singleton.mp hx']
      exact (GaussArrow.isNonDegenerate_iff _).mpr fun hp ↦ by
        simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, Prod.mk.injEq] at hp
        omega
  · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · rw [Finset.mem_singleton.mp hy']
      exact disjointEndpoints_mk_one (by omega) (by omega) (by omega) (by omega)
    · rw [Finset.mem_singleton.mp hx']
      exact disjointEndpoints_mk_one (by omega) (by omega) (by omega) (by omega)
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
      exact (hxy rfl).elim

private lemma omega2_cancel_sum (sdir : Bool) :
    aBool false * aBool false + aBool (!sdir) * aBool sdir * arrowLoopVal +
      aBool true * aBool true = 0 := by
  cases sdir <;> simp only [aBool_def, arrowLoopVal_eq_sq, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true]
  · calc
      arrowAInv * arrowAInv + arrowA * arrowAInv * -(arrowA ^ 2 + arrowAInv ^ 2) +
          arrowA * arrowA
        = arrowAInv ^ 2 + 1 * -(arrowA ^ 2 + arrowAInv ^ 2) + arrowA ^ 2 := by
            rw [arrowA_mul_arrowAInv]; ring
      _ = 0 := by ring
  · calc
      arrowAInv * arrowAInv + arrowAInv * arrowA * -(arrowA ^ 2 + arrowAInv ^ 2) +
          arrowA * arrowA
        = arrowAInv ^ 2 + 1 * -(arrowA ^ 2 + arrowAInv ^ 2) + arrowA ^ 2 := by
            rw [mul_comm arrowAInv arrowA, arrowA_mul_arrowAInv]; ring
      _ = 0 := by ring

private lemma arrowPoly_omega2_scaled {aPos aNeg : GaussArrow 1} {D₀ : GaussDiagram 1}
    (hD₀ : D₀.IsWellFormed) (h₂ : IsOmega2Pair aPos aNeg D₀)
    (seg : Fin 2 → ℕ × ℕ) (hseg : ∀ i : Fin 2, (seg i).1 < (seg i).2)
    (hdisj_seg : ∀ i j : Fin 2, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin 2, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hin0 : ∀ c : Bool, let p := if c then aNeg else aPos
      (seg 0).1 < endptPos (p, false) ∧ endptPos (p, false) < (seg 0).2)
    (hin1 : ∀ c : Bool, let p := if c then aNeg else aPos
      (seg 1).1 < endptPos (p, true) ∧ endptPos (p, true) < (seg 1).2) :
    arrowPoly (insert aPos (insert aNeg D₀)) = arrowPoly D₀ := by
  classical
  have ⟨haPos_notMem, haNeg_notMem, hsPos, hsNeg, _, _, hTail_ne, hHead_ne, _, _⟩ := h₂
  -- Step 1: Isolate `{aPos, aNeg}` inside `seg 0, seg 1` and transport local half-edges to `V2`.
  have hne : aPos ≠ aNeg := fun h ↦ by
    have hs := congrArg GaussArrow.isPositive h
    rw [hsPos, hsNeg] at hs; cases hs
  let Lset : GaussDiagram 1 := {aPos, aNeg}
  have hL : Lset.IsWellFormed := isWellFormed_omega2_local h₂
  have hL_ins : insert aPos (insert aNeg D₀) = Lset ∪ D₀ := by
    ext x; simp [Lset, Finset.mem_insert]
  have hD : (Lset ∪ D₀).IsWellFormed := by
    rw [← hL_ins]; exact isWellFormed_insert_omega2 hD₀ h₂
  have hinside : ∀ x ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin 2, (seg i).1 < endptPos (x, ih) ∧ endptPos (x, ih) < (seg i).2 := by
    intro x hx ih
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · cases ih <;> [exact ⟨0, hin0 false⟩; exact ⟨1, hin1 false⟩]
    · rw [Finset.mem_singleton.mp hx']
      cases ih <;> [exact ⟨0, hin0 true⟩; exact ⟨1, hin1 true⟩]
  have hdisj_LD : Disjoint Lset D₀ := disjoint_of_inside_avoids seg hseg hav hinside
  have hLne : Lset.Nonempty := ⟨aPos, Finset.mem_insert_self _ _⟩
  let aPL : ↥Lset := ⟨aPos, Finset.mem_insert_self _ _⟩
  let aNL : ↥Lset := ⟨aNeg, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have haL_ne : aPL ≠ aNL := fun h ↦ hne (congrArg Subtype.val h)
  have hL_cases : ∀ x : ↥Lset, x = aPL ∨ x = aNL := fun x ↦ by
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hx))
  let eL : ↥Lset ≃ Fin 2 :=
    { toFun := fun x ↦ if x = aPL then 0 else 1
      invFun := fun i ↦ if i = 0 then aPL else aNL
      left_inv := fun x ↦ by rcases hL_cases x with rfl | rfl <;> simp [haL_ne.symm]
      right_inv := fun i ↦ by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · simp
        · simp [haL_ne.symm] }
  let e : (↥Lset × Bool × Bool) ⊕ (Fin 2 × Bool) ≃ V2 :=
    Equiv.sumCongr (Equiv.prodCongr eL (Equiv.refl _)) (Equiv.refl _)
  -- Step 2: Order the endpoints inside `seg 0` and `seg 1`, and match `locBeta` to `beta2 e₁ e₂`.
  let e₁ := decide (aPos.tailPos < aNeg.tailPos)
  let e₂ := decide (aPos.headPos < aNeg.headPos)
  have hseg_disj : ∀ {i j : Fin 2}, i ≠ j →
      (seg i).2 < (seg j).1 ∨ (seg j).2 < (seg i).1 := fun {i j} hij ↦ by
    have h := (disjointSegments_iff (seg i).1 (seg i).2 (seg j).1 (seg j).2).mp (hdisj_seg i j hij)
    rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le,
      min_eq_left (hseg j).le, max_eq_right (hseg j).le] at h
    exact h.2.2
  have hin0_out : ∀ {p : ↥Lset × Bool}, (seg 0).1 < endptPos (p.1.1, p.2) →
      endptPos (p.1.1, p.2) < (seg 0).2 → p = (aPL, false) ∨ p = (aNL, false) := by
    rintro ⟨x, ih⟩ hlt1 hlt2
    have h01 := hseg_disj (by decide : (0 : Fin 2) ≠ 1)
    rcases hL_cases x with rfl | rfl <;> cases ih
    · exact Or.inl rfl
    · exfalso; have hp := hin1 false
      dsimp only [aPL] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hp
      rcases h01 with h01 | h01 <;> omega
    · exact Or.inr rfl
    · exfalso; have hp := hin1 true
      dsimp only [aNL] at *; simp only [↓reduceIte] at hp
      rcases h01 with h01 | h01 <;> omega
  have hin1_out : ∀ {p : ↥Lset × Bool}, (seg 1).1 < endptPos (p.1.1, p.2) →
      endptPos (p.1.1, p.2) < (seg 1).2 → p = (aPL, true) ∨ p = (aNL, true) := by
    rintro ⟨x, ih⟩ hlt1 hlt2
    have h01 := hseg_disj (by decide : (0 : Fin 2) ≠ 1)
    rcases hL_cases x with rfl | rfl <;> cases ih
    · exfalso; have hp := hin0 false
      dsimp only [aPL] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hp
      rcases h01 with h01 | h01 <;> omega
    · exact Or.inl rfl
    · exfalso; have hp := hin0 true
      dsimp only [aNL] at *; simp only [↓reduceIte] at hp
      rcases h01 with h01 | h01 <;> omega
    · exact Or.inr rfl
  let u0₁ : ↥Lset × Bool := if e₁ then (aPL, false) else (aNL, false)
  let u0₂ : ↥Lset × Bool := if e₁ then (aNL, false) else (aPL, false)
  let u1₁ : ↥Lset × Bool := if e₂ then (aPL, true) else (aNL, true)
  let u1₂ : ↥Lset × Bool := if e₂ then (aNL, true) else (aPL, true)
  have hu0_ord : (seg 0).1 < endptPos (u0₁.1.1, u0₁.2) ∧
      endptPos (u0₁.1.1, u0₁.2) < endptPos (u0₂.1.1, u0₂.2) ∧
      endptPos (u0₂.1.1, u0₂.2) < (seg 0).2 := by
    have h0t := hin0 true; have h0f := hin0 false
    dsimp only at h0t h0f
    simp only [↓reduceIte, Bool.false_eq_true, endptPos_def] at h0t h0f
    cases h : e₁
    · have hgt : aNeg.tailPos < aPos.tailPos := by
        have hn : ¬aPos.tailPos < aNeg.tailPos := by simpa [e₁] using h
        omega
      simp only [u0₁, u0₂, h, ↓reduceIte, Bool.false_eq_true, endptPos_def, aPL, aNL]
      exact ⟨h0t.1, hgt, h0f.2⟩
    · have hlt : aPos.tailPos < aNeg.tailPos := by simpa [e₁] using h
      simp only [u0₁, u0₂, h, ↓reduceIte, endptPos_def, aPL, aNL]
      exact ⟨h0f.1, hlt, h0t.2⟩
  have hu1_ord : (seg 1).1 < endptPos (u1₁.1.1, u1₁.2) ∧
      endptPos (u1₁.1.1, u1₁.2) < endptPos (u1₂.1.1, u1₂.2) ∧
      endptPos (u1₂.1.1, u1₂.2) < (seg 1).2 := by
    have h1t := hin1 true; have h1f := hin1 false
    dsimp only at h1t h1f
    simp only [↓reduceIte, Bool.false_eq_true, endptPos_def] at h1t h1f
    cases h : e₂
    · have hgt : aNeg.headPos < aPos.headPos := by
        have hn : ¬aPos.headPos < aNeg.headPos := by simpa [e₂] using h
        omega
      simp only [u1₁, u1₂, h, ↓reduceIte, Bool.false_eq_true, endptPos_def, aPL, aNL]
      exact ⟨h1t.1, hgt, h1f.2⟩
    · have hlt : aPos.headPos < aNeg.headPos := by simpa [e₂] using h
      simp only [u1₁, u1₂, h, ↓reduceIte, endptPos_def, aPL, aNL]
      exact ⟨h1f.1, hlt, h1t.2⟩
  have hβ_0 := locBeta_two_pts_seg seg hL hseg hdisj_seg hinside 0 u0₁ u0₂
    hu0_ord.1 hu0_ord.2.1 hu0_ord.2.2 fun p h1 h2 ↦ by
      rcases hin0_out h1 h2 with rfl | rfl <;> cases h : e₁ <;> simp [u0₁, u0₂, h]
  have hβ_1 := locBeta_two_pts_seg seg hL hseg hdisj_seg hinside 1 u1₁ u1₂
    hu1_ord.1 hu1_ord.2.1 hu1_ord.2.2 fun p h1 h2 ↦ by
      rcases hin1_out h1 h2 with rfl | rfl <;> cases h : e₂ <;> simp [u1₁, u1₂, h]
  have hβ_eq : ∀ v, e (locBeta seg hL hseg hdisj_seg hinside v) = beta2 e₁ e₂ (e v) := by
    have he0 : eL aPL = 0 := by simp [eL]
    have he1 : eL aNL = 1 := by simp [eL, haL_ne.symm]
    rcases hβ_0 with ⟨h01, h02, h03, h04, h05, h06⟩
    rcases hβ_1 with ⟨h11, h12, h13, h14, h15, h16⟩
    rintro (⟨x, ih, d⟩ | ⟨i, d⟩)
    · rcases hL_cases x with rfl | rfl <;>
        cases ih <;> cases d <;> cases h1 : e₁ <;> cases h2 : e₂ <;> (
          simp only [u0₁, u0₂, h1, ↓reduceIte, Bool.false_eq_true] at h02 h03 h05 h06
          simp only [u1₁, u1₂, h2, ↓reduceIte, Bool.false_eq_true] at h12 h13 h15 h16
          first | rw [h02] | rw [h03] | rw [h05] | rw [h06] |
                  rw [h12] | rw [h13] | rw [h15] | rw [h16]
          simp [e, he0, he1, beta2, beta2Fun])
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · cases d <;> cases h1 : e₁ <;> (
          simp only [u0₁, u0₂, h1, ↓reduceIte, Bool.false_eq_true] at h01 h04
          first | rw [h01] | rw [h04]
          simp [e, he0, he1, beta2, beta2Fun])
      · cases d <;> cases h2 : e₂ <;> (
          simp only [u1₁, u1₂, h2, ↓reduceIte, Bool.false_eq_true] at h11 h14
          first | rw [h11] | rw [h14]
          simp [e, he0, he1, beta2, beta2Fun])
  -- Step 3: Transfer local boundary return maps, weights, and closed-loop factors to the model.
  let mkσL : Bool → Bool → Lset → Bool := fun b₀ b₁ x ↦ if x = aPL then b₀ else b₁
  have hret_of : ∀ (b₀ b₁ : Bool),
      let σL := mkσL b₀ b₁
      retBdry (localAlpha Lset 2 σL) (locBeta seg hL hseg hdisj_seg hinside)
        (localAlpha_involutive Lset 2 σL) (locBeta_involutive seg hL hseg hdisj_seg hinside) =
        retBdry (alpha2 b₀ b₁) (beta2 e₁ e₂) (alpha2_inv b₀ b₁) (beta2_inv e₁ e₂) ∧
      bdryWeight (localAlpha Lset 2 σL) (locBeta seg hL hseg hdisj_seg hinside)
        (localWeight Lset 2 σL) =
        bdryWeight (alpha2 b₀ b₁) (beta2 e₁ e₂) (weight2 b₀ b₁) ∧
      closedPart (localAlpha Lset 2 σL) (locBeta seg hL hseg hdisj_seg hinside)
        (localWeight Lset 2 σL) =
        closedPart (alpha2 b₀ b₁) (beta2 e₁ e₂) (weight2 b₀ b₁) ∧
      (∀ b : B2, retBdry (alpha2 b₀ b₁) (beta2 e₁ e₂) (alpha2_inv b₀ b₁) (beta2_inv e₁ e₂) b =
        retTarget (0, false) (step2 e₁ e₂ b₀ b₁) b) ∧
      (∀ b : B2, bdryWeight (alpha2 b₀ b₁) (beta2 e₁ e₂) (weight2 b₀ b₁) b =
        retSum (0, false) (step2 e₁ e₂ b₀ b₁) (weight2 b₀ b₁) b) := by
    intro b₀ b₁ σL
    have hα_eq : ∀ z, Equiv.sumCongr e (Equiv.refl B2) (localAlpha Lset 2 σL z) =
        alpha2 b₀ b₁ (Equiv.sumCongr e (Equiv.refl B2) z) := by
      rintro ((⟨x, ih, d⟩ | ⟨i, d⟩) | ⟨i, d⟩)
      · rcases hL_cases x with rfl | rfl
        · simp [localAlpha_inl_inl, diagramAlpha_apply, alpha2, alpha2Fun, e, eL, σL, mkσL,
            aPL, hsPos]
        · simp [localAlpha_inl_inl, diagramAlpha_apply, alpha2, alpha2Fun, e, eL, σL, mkσL,
            haL_ne.symm, aNL, hsNeg]
      · simp [alpha2, alpha2Fun, e]
      · simp [alpha2, alpha2Fun, e]
    have hw_eq : ∀ v, weight2 b₀ b₁ (e v) = localWeight Lset 2 σL v := by
      rintro (⟨x, ih, d⟩ | ⟨i, d⟩)
      · rcases hL_cases x with rfl | rfl
        · simp [e, eL, weight2, σL, mkσL, GaussArrow.signInt_def, aPL, hsPos]
        · simp [e, eL, weight2, σL, mkσL, haL_ne.symm, GaussArrow.signInt_def, aNL, hsNeg]
      · simp [e, weight2]
    have hr := retBdry_bdryWeight_of_equiv e (localAlpha_involutive Lset 2 σL)
      (locBeta_involutive seg hL hseg hdisj_seg hinside)
      (alpha2_inv b₀ b₁) (beta2_inv e₁ e₂)
      hα_eq hβ_eq hw_eq (step2 e₁ e₂ b₀ b₁) (retStep_2 e₁ e₂ b₀ b₁) (0, false)
      (omega2_ret_check e₁ e₂ b₀ b₁)
    exact ⟨hr.1, hr.2.1, closedPart_congr_equiv e hα_eq hβ_eq hw_eq, hr.2.2.1, hr.2.2.2⟩
  have hprod_L : ∀ (b₀ b₁ : Bool),
      (∏ x : Lset, if mkσL b₀ b₁ x then arrowA else arrowAInv) = aBool b₀ * aBool b₁ := by
    intro b₀ b₁
    rw [Fintype.prod_equiv eL _ (fun i ↦ if i = 0 then aBool b₀ else aBool b₁) fun x ↦ by
      rcases hL_cases x with rfl | rfl <;> simp [eL, mkσL, aBool_def, haL_ne.symm]]
    rw [Fin.prod_univ_two]; rfl
  -- Step 4: Sum over the four local smoothing states; one survives and three cancel to zero.
  let sdir := (e₁ == e₂)
  have hsum_L : ∀ σ₀ : D₀ → Bool,
      (∑ σL : Lset → Bool,
        arrowStateTerm hD fun x ↦
          if hx : x.1 ∈ Lset then σL ⟨x.1, hx⟩
          else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩) =
        arrowStateTerm hD₀ σ₀ := by
    intro σ₀
    let eFin2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun f ↦ funext fun i ↦ by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · rfl
          · simp [show (1 : Fin 2) ≠ 0 by decide]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let eBool2 : (Lset → Bool) ≃ Bool × Bool :=
      (Equiv.arrowCongr eL (Equiv.refl Bool)).trans eFin2
    rw [Fintype.sum_equiv eBool2 _ (fun p ↦ arrowStateTerm hD fun x ↦
        if hx : x.1 ∈ Lset then mkσL p.1 p.2 ⟨x.1, hx⟩
        else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
      fun f ↦ by
        congr 1; funext x; by_cases hx : x.1 ∈ Lset
        · rcases hL_cases ⟨x.1, hx⟩ with hxa | hxa
          · simp [hx, hxa, mkσL, eBool2, eFin2, eL]
          · simp [hx, hxa, mkσL, eBool2, eFin2, eL, haL_ne.symm]
        · simp [hx]]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    let outer : Equiv.Perm B2 → (B2 → ℤ) → ArrowPolyRing := fun r bw ↦
      MvPolynomial.C (∏ b : D₀, if σ₀ b then arrowA else arrowAInv) *
      closedPart (extAlpha D₀ 2 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav) (extWeight D₀ 2 σ₀) *
      loopTerm (Equiv.sumCongr r (retBdry (extAlpha D₀ 2 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav)
          (extAlpha_involutive D₀ 2 σ₀) (extBeta_involutive seg hD₀ hseg hdisj_seg hav)))
        (Equiv.sumComm B2 B2)
        (Sum.elim (bdryWeight (extAlpha D₀ 2 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav)
          (extWeight D₀ 2 σ₀)) bw)
    have hterm_rw : ∀ b₀ b₁ : Bool,
        arrowStateTerm hD (fun x ↦ if hx : x.1 ∈ Lset then mkσL b₀ b₁ ⟨x.1, hx⟩
          else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩) =
        MvPolynomial.C (aBool b₀ * aBool b₁) *
          closedPart (alpha2 b₀ b₁) (beta2 e₁ e₂) (weight2 b₀ b₁) *
          outer (retBdry (alpha2 b₀ b₁) (beta2 e₁ e₂) (alpha2_inv b₀ b₁) (beta2_inv e₁ e₂))
            (bdryWeight (alpha2 b₀ b₁) (beta2 e₁ e₂) (weight2 b₀ b₁)) := by
      intro b₀ b₁
      have hfac := arrowStateTerm_segment_factor hD₀ hL hD hLne seg hseg hdisj_seg hav hinside
        (mkσL b₀ b₁) σ₀
      have hr := hret_of b₀ b₁
      rw [hfac, hprod_L, hr.1, hr.2.1, hr.2.2.1]
      dsimp only [outer]; ring
    have hsurv_out :
        outer (retBdry (alpha2 sdir (!sdir)) (beta2 e₁ e₂)
            (alpha2_inv sdir (!sdir)) (beta2_inv e₁ e₂))
          (bdryWeight (alpha2 sdir (!sdir)) (beta2 e₁ e₂) (weight2 sdir (!sdir))) =
        arrowStateTerm hD₀ σ₀ := by
      have hr := hret_of sdir (!sdir)
      have hre : retBdry (alpha2 sdir (!sdir)) (beta2 e₁ e₂)
          (alpha2_inv sdir (!sdir)) (beta2_inv e₁ e₂) =
          retBdry (emptyTangleAlpha 2) 1 (emptyTangleAlpha_involutive 2) (fun x ↦ x.elim) := by
        refine Equiv.ext fun b ↦ ?_
        rw [hr.2.2.2.1 b, retBdry_emptyTangle 2 b]
        have hchk := (omega2_ret_surviving_check e₁ e₂ b).1
        rw [retTarget_def] at hchk ⊢
        exact hchk
      have hbe : bdryWeight (alpha2 sdir (!sdir)) (beta2 e₁ e₂) (weight2 sdir (!sdir)) =
          bdryWeight (emptyTangleAlpha 2) 1 (0 : Empty → ℤ) := by
        funext b
        rw [hr.2.2.2.2 b, bdryWeight_emptyTangle 2 b]
        have hchk := (omega2_ret_surviving_check e₁ e₂ b).2
        rw [retSum_def] at hchk ⊢
        exact hchk
      have hglue := loopTerm_empty_glue_ext hD₀ seg hseg hdisj_seg hav σ₀
      dsimp only [outer]
      rw [hre, hbe, mul_assoc, ← hglue, ← arrowStateTerm_def]
    have hcp_bdry : ∀ b₀ b₁ : Bool, (b₀, b₁) ≠ (!sdir, sdir) →
        closedPart (alpha2 b₀ b₁) (beta2 e₁ e₂) (weight2 b₀ b₁) = 1 := fun b₀ b₁ hne_s ↦
      closedPart_eq_one_of_bdry_range _ (step2 e₁ e₂ b₀ b₁) (retStep_2 e₁ e₂ b₀ b₁) 8
        (omega2_closed_bdry_check e₁ e₂ b₀ b₁ hne_s)
    have hcp_loop : closedPart (alpha2 (!sdir) sdir) (beta2 e₁ e₂) (weight2 (!sdir) sdir) =
        MvPolynomial.C arrowLoopVal := by
      have hlc := omega2_closed_loop_check e₁ e₂
      exact closedPart_eq_arrowLoopVal_of_cycle
        (alpha2_inv (!sdir) sdir) (beta2_inv e₁ e₂)
        (weight2_anti (!sdir) sdir) (step2 e₁ e₂ (!sdir) sdir) (retStep_2 e₁ e₂ (!sdir) sdir)
        (Sum.inl (0, false, e₁)) 2 (by decide) hlc.1 hlc.2.1 (nodup_of_listNodupBool hlc.2.2.1)
        hlc.2.2.2.1
        fun v ↦ by
          rcases hlc.2.2.2.2 v with h | h | h
          · exact Or.inl (List.mem_of_elem_eq_true h)
          · exact Or.inr (Or.inl (List.mem_of_elem_eq_true h))
          · exact Or.inr (Or.inr h)
    have hrc_eq : ∀ (b₀ b₁ : Bool),
        (∀ b : B2, retTarget (0, false) (step2 e₁ e₂ b₀ b₁) b =
            retTarget (0, false) (step2 e₁ e₂ false false) b) →
        (∀ b : B2, retSum (0, false) (step2 e₁ e₂ b₀ b₁) (weight2 b₀ b₁) b =
            retSum (0, false) (step2 e₁ e₂ false false) (weight2 false false) b) →
        outer (retBdry (alpha2 b₀ b₁) (beta2 e₁ e₂) (alpha2_inv b₀ b₁) (beta2_inv e₁ e₂))
            (bdryWeight (alpha2 b₀ b₁) (beta2 e₁ e₂) (weight2 b₀ b₁)) =
          outer (retBdry (alpha2 false false) (beta2 e₁ e₂)
              (alpha2_inv false false) (beta2_inv e₁ e₂))
            (bdryWeight (alpha2 false false) (beta2 e₁ e₂) (weight2 false false)) := by
      intro b₀ b₁ hrt hrs
      have hr1 := hret_of b₀ b₁
      have hr0 := hret_of false false
      congr 1
      · refine Equiv.ext fun b ↦ ?_
        rw [hr1.2.2.2.1 b, hr0.2.2.2.1 b]
        exact hrt b
      · funext b
        rw [hr1.2.2.2.2 b, hr0.2.2.2.2 b]
        exact hrs b
    have hrc_loop := hrc_eq (!sdir) sdir
      (fun b ↦ (omega2_ret_cancel_check e₁ e₂ b).1)
      (fun b ↦ (omega2_ret_cancel_check e₁ e₂ b).2.1)
    have hrc_tt := hrc_eq true true
      (fun b ↦ (omega2_ret_cancel_check e₁ e₂ b).2.2.1)
      (fun b ↦ (omega2_ret_cancel_check e₁ e₂ b).2.2.2)
    have hcombine : ∀ (s : Bool) (out : ArrowPolyRing),
        MvPolynomial.C (aBool s * aBool (!s)) * 1 * arrowStateTerm hD₀ σ₀ +
          MvPolynomial.C (aBool false * aBool false + aBool (!s) * aBool s * arrowLoopVal +
            aBool true * aBool true) * out =
          arrowStateTerm hD₀ σ₀ := fun s out ↦ by
      rw [aBool_mul_not s, omega2_cancel_sum s, map_one, map_zero, zero_mul, add_zero,
        one_mul, one_mul]
    rw [hterm_rw false false, hterm_rw false true, hterm_rw true false, hterm_rw true true]
    let outFF : ArrowPolyRing :=
      outer (retBdry (alpha2 false false) (beta2 e₁ e₂) (alpha2_inv false false) (beta2_inv e₁ e₂))
        (bdryWeight (alpha2 false false) (beta2 e₁ e₂) (weight2 false false))
    cases hs : sdir
    · rw [hs] at hsurv_out hcp_loop hrc_loop
      have hff := hcp_bdry false false (by simp [hs])
      have hft := hcp_bdry false true (by simp [hs])
      have htt := hcp_bdry true true (by simp [hs])
      simp only [Bool.not_false] at hsurv_out hcp_loop hrc_loop
      rw [hff, hft, htt, hcp_loop, hsurv_out, hrc_loop, hrc_tt]
      calc
        _ = MvPolynomial.C (aBool false * aBool (!false)) * 1 * arrowStateTerm hD₀ σ₀ +
            MvPolynomial.C (aBool false * aBool false +
              aBool (!false) * aBool false * arrowLoopVal + aBool true * aBool true) * outFF := by
            simp only [Bool.not_false, map_add, map_mul]; dsimp only [outFF]; ring
        _ = arrowStateTerm hD₀ σ₀ := hcombine false outFF
    · rw [hs] at hsurv_out hcp_loop hrc_loop
      have hff := hcp_bdry false false (by simp [hs])
      have htf := hcp_bdry true false (by simp [hs])
      have htt := hcp_bdry true true (by simp [hs])
      simp only [Bool.not_true] at hsurv_out hcp_loop hrc_loop
      rw [hff, htf, htt, hcp_loop, hsurv_out, hrc_loop, hrc_tt]
      calc
        _ = MvPolynomial.C (aBool true * aBool (!true)) * 1 * arrowStateTerm hD₀ σ₀ +
            MvPolynomial.C (aBool false * aBool false +
              aBool (!true) * aBool true * arrowLoopVal + aBool true * aBool true) * outFF := by
            simp only [Bool.not_true, map_add, map_mul]; dsimp only [outFF]; ring
        _ = arrowStateTerm hD₀ σ₀ := hcombine true outFF
  -- Step 5: The opposite-signed pair leaves writhe unchanged; sum over exterior states.
  have hwr : diagramWrithe (Lset ∪ D₀) = diagramWrithe D₀ := by
    rw [← hL_ins, diagramWrithe_def, Finset.sum_insert (by simp [hne, haPos_notMem]),
      Finset.sum_insert haNeg_notMem, ← diagramWrithe_def, GaussArrow.signInt_def,
      GaussArrow.signInt_def, hsPos, hsNeg]
    simp
  rw [hL_ins, arrowPoly_of_isWellFormed hD, arrowPoly_of_isWellFormed hD₀, hwr,
    sum_union_factor hdisj_LD]
  congr 1
  exact Finset.sum_congr rfl fun σ₀ _ ↦ hsum_L σ₀

private lemma isOmega2Pair_reparam_scale3 {aPos aNeg : GaussArrow 1} {D₀ : GaussDiagram 1}
    (h₂ : IsOmega2Pair aPos aNeg D₀) :
    IsOmega2Pair (aPos.reparam scale3) (aNeg.reparam scale3) (reparamDiagram scale3 D₀) := by
  have hinj := GaussArrow.reparam_injective (fun i ↦ (strictMono_scale3 i).injective)
  rcases h₂ with ⟨hp, hn, hsP, hsN, _, _, htp, hhp, hds_fn, hav⟩
  have hds := hds_fn (Subsingleton.elim _ _)
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, hsP, hsN, Subsingleton.elim _ _, Subsingleton.elim _ _,
    ?_, ?_, fun _ ↦ ?_, fun b hb ↦ ?_⟩
  · rcases Finset.mem_image.mp (by simpa [reparamDiagram_def] using hm) with ⟨x, hx, hxa⟩
    exact hp (hinj hxa ▸ hx)
  · rcases Finset.mem_image.mp (by simpa [reparamDiagram_def] using hm) with ⟨x, hx, hxa⟩
    exact hn (hinj hxa ▸ hx)
  · simp only [GaussArrow.tailPos_reparam, scale3_apply]; omega
  · simp only [GaussArrow.headPos_reparam, scale3_apply]; omega
  · rcases hds with ⟨_, _, _⟩
    simp only [disjointSegments_iff, GaussArrow.tailPos_reparam,
      GaussArrow.headPos_reparam, scale3_apply]
    refine ⟨by omega, by omega, ?_⟩
    rcases ‹_ ∨ _› with _ | _ <;> [left; right] <;> omega
  · rcases Finset.mem_image.mp (by simpa [reparamDiagram_def] using hb) with ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · refine avoidsSegment_reparam_scale3 (hav x hx).1 ?_ ?_ <;>
        simp only [GaussArrow.tailPos_reparam, scale3_apply] <;> omega
    · refine avoidsSegment_reparam_scale3 (hav x hx).2 ?_ ?_ <;>
        simp only [GaussArrow.headPos_reparam, scale3_apply] <;> omega

/-- Invariance of `arrowPoly` under a Reidemeister II (`Ω₂`) move inserting an opposite-signed
bigon pair into a `1`-component Gauss diagram. -/
theorem arrowPoly_omega2 {aPos aNeg : GaussArrow 1} {D₀ : GaussDiagram 1}
    (h₂ : IsOmega2Pair aPos aNeg D₀) :
    arrowPoly (insert aPos (insert aNeg D₀)) = arrowPoly D₀ := by
  by_cases hD₀ : D₀.IsWellFormed
  · have ⟨_, _, _, _, _, _, _, _, hds_fn, hav_pair⟩ := h₂
    let aPos' := aPos.reparam scale3
    let aNeg' := aNeg.reparam scale3
    let D₀' := reparamDiagram scale3 D₀
    have h₂' : IsOmega2Pair aPos' aNeg' D₀' := isOmega2Pair_reparam_scale3 h₂
    have hD₀' : D₀'.IsWellFormed :=
      (isWellFormed_reparamDiagram_iff (fun i ↦ (strictMono_scale3 i).injective) D₀).mpr hD₀
    let seg : Fin 2 → ℕ × ℕ := fun i ↦ match i with
      | 0 => (3 * min aPos.tailPos aNeg.tailPos + 1, 3 * max aPos.tailPos aNeg.tailPos + 3)
      | 1 => (3 * min aPos.headPos aNeg.headPos + 1, 3 * max aPos.headPos aNeg.headPos + 3)
    have hseg : ∀ i : Fin 2, (seg i).1 < (seg i).2 := fun i ↦ by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have : min aPos.tailPos aNeg.tailPos ≤ max aPos.tailPos aNeg.tailPos := min_le_max
        dsimp only [seg]; omega
      · have : min aPos.headPos aNeg.headPos ≤ max aPos.headPos aNeg.headPos := min_le_max
        dsimp only [seg]; omega
    have hdisj_seg : ∀ i j : Fin 2, i ≠ j →
        DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2 := by
      rcases hds_fn (Subsingleton.elim _ _) with ⟨_, _, hord⟩
      intro i j hij
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact (hij rfl).elim
        · simp only [disjointSegments_iff, seg]
          refine ⟨by omega, by omega, ?_⟩
          rcases hord with _ | _ <;> [left; right] <;> omega
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · simp only [disjointSegments_iff, seg]
          refine ⟨by omega, by omega, ?_⟩
          rcases hord with _ | _ <;> [right; left] <;> omega
        · exact (hij rfl).elim
    have hav' : ∀ b ∈ D₀', ∀ i : Fin 2, AvoidsSegment b 0 (seg i).1 (seg i).2 := by
      intro b hb i
      rcases Finset.mem_image.mp (by simpa [D₀', reparamDiagram_def] using hb) with ⟨x, hx, rfl⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [Subsingleton.elim (0 : Fin 1) aPos.tailComp]
        exact avoidsSegment_reparam_scale3 (hav_pair x hx).1
          (by dsimp only [seg]; omega) (by dsimp only [seg]; omega)
      · rw [Subsingleton.elim (0 : Fin 1) aPos.headComp]
        exact avoidsSegment_reparam_scale3 (hav_pair x hx).2
          (by dsimp only [seg]; omega) (by dsimp only [seg]; omega)
    have hin0 : ∀ c : Bool, let p := if c then aNeg' else aPos'
        (seg 0).1 < endptPos (p, false) ∧ endptPos (p, false) < (seg 0).2 := fun c ↦ by
      cases c <;> simp only [↓reduceIte, Bool.false_eq_true, seg, endptPos_def,
        GaussArrow.tailPos_reparam, aPos', aNeg', scale3_apply] <;> omega
    have hin1 : ∀ c : Bool, let p := if c then aNeg' else aPos'
        (seg 1).1 < endptPos (p, true) ∧ endptPos (p, true) < (seg 1).2 := fun c ↦ by
      cases c <;> simp only [↓reduceIte, Bool.false_eq_true, seg, endptPos_def,
        GaussArrow.headPos_reparam, aPos', aNeg', scale3_apply] <;> omega
    have hrep : reparamDiagram scale3 (insert aPos (insert aNeg D₀)) =
        insert aPos' (insert aNeg' D₀') := by
      rw [reparamDiagram_def, Finset.image_insert, Finset.image_insert, ← reparamDiagram_def]
    rw [← arrowPoly_reparamDiagram strictMono_scale3 (insert aPos (insert aNeg D₀)),
      ← arrowPoly_reparamDiagram strictMono_scale3 D₀, hrep]
    exact arrowPoly_omega2_scaled hD₀' h₂' seg hseg hdisj_seg hav' hin0 hin1
  · have hD : ¬(insert aPos (insert aNeg D₀)).IsWellFormed := fun h ↦
      hD₀ (h.subset (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)))
    rw [arrowPoly_of_not_isWellFormed hD, arrowPoly_of_not_isWellFormed hD₀]

end OmegaTwo

end PaperLib.KnotTheory.Virtual
