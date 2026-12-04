/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.VirtualParityArrow

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Parity Projection Functoriality and Well-Formedness Invariance

This module proves functorial invariance of Manturov's parity projection `Π(D)` under
Reidemeister III (`Ω₃`) moves and closed-`S¹` Reidemeister equivalence, and proves that
well-formedness is preserved along closed-`S¹` Reidemeister equivalence on `1`-component Gauss
diagrams. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.KnotTheory.Virtual.parityProjection_eqv_of_isOmega3`: functoriality of
  `parityProjection` under Reidemeister III (`Ω₃`) moves.
* `PaperLib.KnotTheory.Virtual.parityProjection_eqv_of_closedCircleReidemeisterEquiv`:
  functoriality of `parityProjection` under closed-`S¹` Reidemeister equivalence.
* `PaperLib.KnotTheory.Virtual.IsWellFormed.of_closedCircleReidemeisterEquiv`: invariance of
  diagram well-formedness along closed-`S¹` Reidemeister equivalence.

## References

* V. O. Manturov, *Parity in knot theory*, Mat. Sb. **201** (2010), no. 5, 65–110; English
  transl. in Sb. Math. **201** (2010), 693–733.
* L. H. Kauffman, *Virtual knot theory* (1999), European Journal of Combinatorics 20, 663–690,
  doi:10.1006/eujc.1999.0314.
* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Ch. 1, ISBN 978-0-387-98254-0.

## Tags

virtual knot, Gauss diagram, Manturov parity, parity projection, Reidemeister moves, well-formedness
-/

public section

open KnotTheory KnotTheory.Virtual

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 1: Manturov's Gaussian Parity Projection Functoriality -/

private def stepLo (lo hi x : ℕ) : ℕ :=
  if x < lo then x else if x ≤ hi then x + (hi - lo) else x + 2 * (hi - lo)

private def stepHi (lo hi x : ℕ) : ℕ :=
  if x ≤ hi then x else x + 2 * (hi - lo)

private lemma strictMono_stepLo (lo hi : ℕ) : StrictMono (stepLo lo hi) := by
  intro x y hxy
  unfold stepLo
  split_ifs <;> omega

private lemma strictMono_stepHi (lo hi : ℕ) : StrictMono (stepHi lo hi) := by
  intro x y hxy
  unfold stepHi
  split_ifs <;> omega

private def alignSeg (useLo : Bool) (p q x : ℕ) : ℕ :=
  if useLo then
    if p < q then stepLo p q x else stepHi q p x
  else
    if p < q then stepHi p q x else stepLo q p x

private lemma strictMono_alignSeg (useLo : Bool) (p q : ℕ) : StrictMono (alignSeg useLo p q) := by
  intro x y hxy
  unfold alignSeg
  split_ifs
  · exact strictMono_stepLo _ _ hxy
  · exact strictMono_stepHi _ _ hxy
  · exact strictMono_stepHi _ _ hxy
  · exact strictMono_stepLo _ _ hxy

private lemma alignSeg_eq_max {p q : ℕ} (hpq : p ≠ q) :
    alignSeg true p q p = max p q ∧ alignSeg false p q q = max p q := by
  unfold alignSeg stepLo stepHi
  by_cases h : p < q
  · simp only [h, ↓reduceIte, max_eq_right h.le, eq_self, Bool.false_eq_true]
    constructor <;> split_ifs <;> omega
  · have hlt : q < p := by omega
    simp only [h, ↓reduceIte, max_eq_left hlt.le, eq_self, Bool.false_eq_true]
    constructor <;> split_ifs <;> omega

private lemma alignSeg_eq_of_avoids {p q x : ℕ} (hx : x < min p q ∨ max p q < x) :
    alignSeg true p q x = alignSeg false p q x := by
  unfold alignSeg stepLo stepHi
  by_cases h : p < q
  · simp only [h, ↓reduceIte, eq_self, Bool.false_eq_true]
    rw [min_eq_left h.le, max_eq_right h.le] at hx
    split_ifs <;> omega
  · simp only [h, ↓reduceIte, eq_self, Bool.false_eq_true]
    have hle : q ≤ p := by omega
    rw [min_eq_right hle, max_eq_left hle] at hx
    split_ifs <;> omega

private lemma eqv_insert_reparam_slide {P₀ : GaussDiagram 1} {p₁ q₁ p₂ q₂ : ℕ} {s : Bool}
    (hp1 : p₁ ≠ q₁) (hp2 : p₂ ≠ q₂) (h12 : DisjointSegments p₁ q₁ p₂ q₂)
    (hav : ∀ b ∈ P₀, AvoidsSegment b 0 p₁ q₁ ∧ AvoidsSegment b 0 p₂ q₂) :
    ClosedCircleReidemeisterEquiv
      (insert ⟨0, p₁, 0, p₂, s⟩ P₀) (insert ⟨0, q₁, 0, q₂, s⟩ P₀) := by
  let f₁ := alignSeg true p₁ q₁
  let g₁ := alignSeg false p₁ q₁
  have hf₁ : StrictMono f₁ := strictMono_alignSeg true p₁ q₁
  have hg₁ : StrictMono g₁ := strictMono_alignSeg false p₁ q₁
  rcases h12 with ⟨_, _, hord⟩
  have hp2_av : p₂ < min p₁ q₁ ∨ max p₁ q₁ < p₂ := by rcases hord with _ | _ <;> omega
  have hq2_av : q₂ < min p₁ q₁ ∨ max p₁ q₁ < q₂ := by rcases hord with _ | _ <;> omega
  have hf_g_p2 : f₁ p₂ = g₁ p₂ := alignSeg_eq_of_avoids hp2_av
  have hf_g_q2 : f₁ q₂ = g₁ q₂ := alignSeg_eq_of_avoids hq2_av
  let f₂ := alignSeg true (f₁ p₂) (f₁ q₂)
  let g₂ := alignSeg false (f₁ p₂) (f₁ q₂)
  have hf₂ : StrictMono f₂ := strictMono_alignSeg true (f₁ p₂) (f₁ q₂)
  have hg₂ : StrictMono g₂ := strictMono_alignSeg false (f₁ p₂) (f₁ q₂)
  let F : Fin 1 → ℕ → ℕ := fun _ x ↦ f₂ (f₁ x)
  let G : Fin 1 → ℕ → ℕ := fun _ x ↦ g₂ (g₁ x)
  have hF : ∀ i, StrictMono (F i) := fun _ ↦ hf₂.comp hf₁
  have hG : ∀ i, StrictMono (G i) := fun _ ↦ hg₂.comp hg₁
  have hmax1_av : max p₁ q₁ < min (f₁ p₂) (f₁ q₂) ∨ max (f₁ p₂) (f₁ q₂) < max p₁ q₁ := by
    have hlt_iff : ∀ a b, f₁ a < f₁ b ↔ a < b := fun _ _ ↦ hf₁.lt_iff_lt
    have h1 : f₁ p₁ = max p₁ q₁ := (alignSeg_eq_max hp1).1
    rw [← h1]
    rcases hord with h12_lt | h21_lt
    · left
      have : p₁ < p₂ ∧ p₁ < q₂ := ⟨by omega, by omega⟩
      exact lt_min ((hlt_iff p₁ p₂).mpr this.1) ((hlt_iff p₁ q₂).mpr this.2)
    · right
      have : p₂ < p₁ ∧ q₂ < p₁ := ⟨by omega, by omega⟩
      exact max_lt ((hlt_iff p₂ p₁).mpr this.1) ((hlt_iff q₂ p₁).mpr this.2)
  have hp1_eq : F 0 p₁ = G 0 q₁ := by
    change f₂ (f₁ p₁) = g₂ (g₁ q₁)
    have h1 : f₁ p₁ = max p₁ q₁ := (alignSeg_eq_max hp1).1
    have h2 : g₁ q₁ = max p₁ q₁ := (alignSeg_eq_max hp1).2
    rw [h1, h2]
    exact alignSeg_eq_of_avoids hmax1_av
  have hp2_eq : F 0 p₂ = G 0 q₂ := by
    change f₂ (f₁ p₂) = g₂ (g₁ q₂)
    have hp2_ne : f₁ p₂ ≠ f₁ q₂ := fun h ↦ hp2 (hf₁.injective h)
    have h1 : f₂ (f₁ p₂) = max (f₁ p₂) (f₁ q₂) := (alignSeg_eq_max hp2_ne).1
    have h2 : g₂ (f₁ q₂) = max (f₁ p₂) (f₁ q₂) := (alignSeg_eq_max hp2_ne).2
    rw [← hf_g_q2, h1, h2]
  have hbg_eq (b : GaussArrow 1) (hb : b ∈ P₀) : b.reparam F = b.reparam G := by
    have h1 := (hav b hb).1; have h2 := (hav b hb).2
    have ht1 : f₁ b.tailPos = g₁ b.tailPos := alignSeg_eq_of_avoids (h1.1 (Subsingleton.elim _ _))
    have hh1 : f₁ b.headPos = g₁ b.headPos := alignSeg_eq_of_avoids (h1.2 (Subsingleton.elim _ _))
    have ht2 : f₁ b.tailPos < min (f₁ p₂) (f₁ q₂) ∨ max (f₁ p₂) (f₁ q₂) < f₁ b.tailPos := by
      rcases h2.1 (Subsingleton.elim _ _) with h | h
      · left; exact lt_min (hf₁ (by omega)) (hf₁ (by omega))
      · right; exact max_lt (hf₁ (by omega)) (hf₁ (by omega))
    have hh2 : f₁ b.headPos < min (f₁ p₂) (f₁ q₂) ∨ max (f₁ p₂) (f₁ q₂) < f₁ b.headPos := by
      rcases h2.2 (Subsingleton.elim _ _) with h | h
      · left; exact lt_min (hf₁ (by omega)) (hf₁ (by omega))
      · right; exact max_lt (hf₁ (by omega)) (hf₁ (by omega))
    apply GaussArrow.ext (GaussArrow.tailComp_reparam F b ▸ (GaussArrow.tailComp_reparam G b).symm)
    · rw [GaussArrow.tailPos_reparam, GaussArrow.tailPos_reparam, Subsingleton.elim b.tailComp 0]
      dsimp only [F, G]; rw [← ht1]; exact alignSeg_eq_of_avoids ht2
    · exact GaussArrow.headComp_reparam F b ▸ (GaussArrow.headComp_reparam G b).symm
    · rw [GaussArrow.headPos_reparam, GaussArrow.headPos_reparam, Subsingleton.elim b.headComp 0]
      dsimp only [F, G]; rw [← hh1]; exact alignSeg_eq_of_avoids hh2
    · rfl
  have hrep_eq : reparamDiagram F (insert ⟨0, p₁, 0, p₂, s⟩ P₀) =
      reparamDiagram G (insert ⟨0, q₁, 0, q₂, s⟩ P₀) := by
    rw [reparamDiagram_def, reparamDiagram_def, Finset.image_insert, Finset.image_insert]
    congr 1
    · exact GaussArrow.ext rfl hp1_eq rfl hp2_eq rfl
    · ext x; simp only [Finset.mem_image]
      exact ⟨fun ⟨b, hb, hbx⟩ ↦ ⟨b, hb, (hbg_eq b hb).symm.trans hbx⟩,
        fun ⟨b, hb, hbx⟩ ↦ ⟨b, hb, (hbg_eq b hb).trans hbx⟩⟩
  refine ClosedCircleReidemeisterEquiv.trans
    (ClosedCircleReidemeisterEquiv.ofBased (GaussReidemeisterEquiv.reparam hF)) ?_
  rw [hrep_eq]
  exact ClosedCircleReidemeisterEquiv.symm
    (ClosedCircleReidemeisterEquiv.ofBased (GaussReidemeisterEquiv.reparam hG))

private lemma parityProjection_insert_filter {D : GaussDiagram 1} (a : GaussArrow 1)
    (p : GaussDiagram 1 → GaussArrow 1 → ZMod 2)
    (hbg : ∀ b ∈ D, p (insert a D) b = p D b) :
    (insert a D).filter (fun b ↦ p (insert a D) b = 0) =
      if p (insert a D) a = 0 then insert a (D.filter fun b ↦ p D b = 0)
      else D.filter fun b ↦ p D b = 0 := by
  by_cases ha : a ∈ D
  · have hins : insert a D = D := Finset.insert_eq_self.mpr ha
    rw [hins]
    split_ifs with hp
    · rw [Finset.insert_eq_self.mpr (Finset.mem_filter.mpr ⟨ha, hp⟩)]
    · rfl
  · split_ifs with hp
    · ext b; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hb, hpb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, (hbg b hb).symm.trans hpb⟩
      · rintro (rfl | ⟨hb, hpb⟩)
        · exact ⟨Or.inl rfl, hp⟩
        · exact ⟨Or.inr hb, (hbg b hb).trans hpb⟩
    · ext b; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hb, hpb⟩
        · exact (hp hpb).elim
        · exact ⟨hb, (hbg b hb).symm.trans hpb⟩
      · rintro ⟨hb, hpb⟩
        exact ⟨Or.inr hb, (hbg b hb).trans hpb⟩

/-- Functorial invariance of Manturov's parity projection `Π` under an `Ω₃` move. -/
theorem parityProjection_eqv_of_isOmega3 {D D' : GaussDiagram 1} (h : IsOmega3Move D D') :
    ClosedCircleReidemeisterEquiv (parityProjection D) (parityProjection D') := by
  rcases h with ⟨D₀, c₁, c₂, c₃, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃, hrest⟩
  dsimp only at hrest
  have hc1 : c₁ = 0 := Subsingleton.elim _ _; subst hc1
  have hc2 : c₂ = 0 := Subsingleton.elim _ _; subst hc2
  have hc3 : c₃ = 0 := Subsingleton.elim _ _; subst hc3
  set a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩; set a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
  set a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩; set a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
  set a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩; set a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
  rcases hrest with ⟨hD, hD', ha12, ha23, ha13, ha'12, ha'23, ha'13,
    hp1, hp2, hp3, hds12, hds23, hds13, hcoh, hav⟩
  have h12 := hds12 rfl; have h23 := hds23 rfl; have h13 := hds13 rfl
  -- Step 1: Apply Manturov's `Ω₃` axiom and decompose both projections by triangle parity.
  obtain ⟨e12, e23, e13, hsum, hbg⟩ :=
    ((isManturovParity_iff _).mp isManturovParity_gaussianParity).2.2.1
      hD hD' ha12 ha23 ha13 ha'12 ha'23 ha'13 hp1 hp2 hp3 h12 h23 h13 hcoh hav
  let P₀ := D₀.filter fun b ↦ gaussianParity D b = 0
  have hP0_fil : (D₀.filter fun b ↦ gaussianParity D' b = 0) = P₀ := by
    ext b; simp only [P₀, Finset.mem_filter]; exact and_congr_right fun hb ↦ by rw [hbg b hb]
  have hP0_sub : P₀ ⊆ D₀ := Finset.filter_subset _ _
  have htri_filt (E E₀ : GaussDiagram 1) (x y z : GaussArrow 1)
      (hE : E = insert x (insert y (insert z E₀))) :
      parityProjection E =
        (if gaussianParity E x = 0 then {x} else ∅) ∪
          (if gaussianParity E y = 0 then {y} else ∅) ∪
          (if gaussianParity E z = 0 then {z} else ∅) ∪
          (E₀.filter fun b ↦ gaussianParity E b = 0) := by
    rw [parityProjection_def, hE]
    ext b; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | rfl | hb, hpb⟩
      · left; left; left; simp [hpb]
      · left; left; right; simp [hpb]
      · left; right; simp [hpb]
      · right; exact ⟨hb, hpb⟩
    · rintro (((hb | hb) | hb) | hb)
      · split_ifs at hb with hp
        · simp only [Finset.mem_singleton] at hb; subst hb; exact ⟨Or.inl rfl, hp⟩
        · cases hb
      · split_ifs at hb with hp
        · simp only [Finset.mem_singleton] at hb; subst hb; exact ⟨Or.inr (Or.inl rfl), hp⟩
        · cases hb
      · split_ifs at hb with hp
        · simp only [Finset.mem_singleton] at hb; subst hb; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hp⟩
        · cases hb
      · exact ⟨Or.inr (Or.inr (Or.inr hb.1)), hb.2⟩
  have hPD := htri_filt D D₀ a₁₂ a₂₃ a₁₃ hD
  have hPD' := htri_filt D' D₀ a'₁₂ a'₂₃ a'₁₃ hD'
  change parityProjection D = _ at hPD
  change parityProjection D' = _ at hPD'
  rw [hP0_fil] at hPD'
  rw [hPD, hPD', ← e12, ← e23, ← e13]
  -- Step 2: Case-split on the triangle parities modulo `2` (`(0, 0, 0)` vs single-even slides).
  have hp_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hp_cases (gaussianParity D a₁₂) with h12_p | h12_p <;>
    rcases hp_cases (gaussianParity D a₂₃) with h23_p | h23_p <;>
    rcases hp_cases (gaussianParity D a₁₃) with h13_p | h13_p
  all_goals
    dsimp only [a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃] at h12_p h23_p h13_p hsum ⊢
    simp only [h12_p, h23_p, h13_p] at hsum ⊢
  · simp only [↓reduceIte, Finset.singleton_union, Finset.insert_union]
    refine ClosedCircleReidemeisterEquiv.ofBased (GaussReidemeisterEquiv.omega3 ?_)
    exact ⟨P₀, 0, 0, 0, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃,
      rfl, rfl, fun h ↦ ha12 (hP0_sub h), fun h ↦ ha23 (hP0_sub h), fun h ↦ ha13 (hP0_sub h),
      fun h ↦ ha'12 (hP0_sub h), fun h ↦ ha'23 (hP0_sub h), fun h ↦ ha'13 (hP0_sub h),
      hp1, hp2, hp3, fun _ ↦ h12, fun _ ↦ h23, fun _ ↦ h13, hcoh, fun b hb ↦ hav b (hP0_sub hb)⟩
  · exfalso; revert hsum; decide
  · exfalso; revert hsum; decide
  · simp only [↓reduceIte, one_ne_zero, Finset.union_empty, Finset.singleton_union]
    exact eqv_insert_reparam_slide hp1 hp2 h12 fun b hb ↦ ⟨(hav b (hP0_sub hb)).1,
      (hav b (hP0_sub hb)).2.1⟩
  · exfalso; revert hsum; decide
  · simp only [↓reduceIte, one_ne_zero, Finset.union_empty, Finset.empty_union,
      Finset.singleton_union]
    exact eqv_insert_reparam_slide hp2.symm hp3.symm h23.swap_left.swap_right
      fun b hb ↦ ⟨(hav b (hP0_sub hb)).2.1.swap, (hav b (hP0_sub hb)).2.2.swap⟩
  · simp only [↓reduceIte, one_ne_zero, Finset.union_empty, Finset.empty_union,
      Finset.singleton_union]
    exact eqv_insert_reparam_slide hp1.symm hp3 h13.swap_left
      fun b hb ↦ ⟨(hav b (hP0_sub hb)).1.swap, (hav b (hP0_sub hb)).2.2⟩
  · exfalso; revert hsum; decide

/-- Functorial invariance of Manturov's parity projection `Π` under closed-`S¹` Reidemeister
equivalence. -/
theorem parityProjection_eqv_of_closedCircleReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') :
    ClosedCircleReidemeisterEquiv (parityProjection D) (parityProjection D') := by
  rcases (isManturovParity_iff _).mp isManturovParity_gaussianParity with
    ⟨hm1, hm2, _, hm4, hm5⟩
  induction h with
  | refl => exact ClosedCircleReidemeisterEquiv.refl _
  | symm _ ih => exact ClosedCircleReidemeisterEquiv.symm ih
  | trans _ _ ih₁ ih₂ => exact ClosedCircleReidemeisterEquiv.trans ih₁ ih₂
  | ofBased hb =>
    induction hb with
    | refl => exact ClosedCircleReidemeisterEquiv.refl _
    | symm _ ih => exact ClosedCircleReidemeisterEquiv.symm ih
    | trans _ _ ih₁ ih₂ => exact ClosedCircleReidemeisterEquiv.trans ih₁ ih₂
    | @omega1 a D₁ h₁ =>
      have hbg : ∀ b ∈ D₁, gaussianParity (insert a D₁) b = gaussianParity D₁ b := fun b hb ↦
        (hm1 h₁).2 b hb
      have h0 : gaussianParity (insert a D₁) a = 0 := (hm1 h₁).1
      rw [parityProjection_def, parityProjection_def,
        parityProjection_insert_filter a gaussianParity hbg,
        ite_eq_left_iff.mpr fun hc ↦ (hc h0).elim]
      refine ClosedCircleReidemeisterEquiv.ofBased (GaussReidemeisterEquiv.omega1 ?_)
      exact ⟨fun hm ↦ h₁.1 (Finset.filter_subset _ _ hm), h₁.2.1, h₁.2.2.1,
        fun b hb ↦ h₁.2.2.2 b (Finset.filter_subset _ _ hb)⟩
    | @omega2 aPos aNeg D₁ h₂ =>
      rcases hm2 h₂ with ⟨heq, hbg⟩
      have hp_eq : parityProjection (insert aPos (insert aNeg D₁)) =
          if gaussianParity (insert aPos (insert aNeg D₁)) aPos = 0 then
            insert aPos (insert aNeg (parityProjection D₁))
          else parityProjection D₁ := by
        rw [parityProjection_def, parityProjection_def]
        ext b; split_ifs with hp <;> simp only [Finset.mem_filter, Finset.mem_insert]
        · constructor
          · rintro ⟨rfl | rfl | hb, hpb⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hb, (hbg b hb).symm.trans hpb⟩)
          · rintro (rfl | rfl | ⟨hb, hpb⟩)
            · exact ⟨Or.inl rfl, hp⟩
            · exact ⟨Or.inr (Or.inl rfl), heq.symm.trans hp⟩
            · exact ⟨Or.inr (Or.inr hb), (hbg b hb).trans hpb⟩
        · constructor
          · rintro ⟨rfl | rfl | hb, hpb⟩
            · exact (hp hpb).elim
            · exact (hp (heq.trans hpb)).elim
            · exact ⟨hb, (hbg b hb).symm.trans hpb⟩
          · rintro ⟨hb, hpb⟩
            exact ⟨Or.inr (Or.inr hb), (hbg b hb).trans hpb⟩
      rw [hp_eq]
      split_ifs
      · have hsub : parityProjection D₁ ⊆ D₁ := by
          rw [parityProjection_def]; exact Finset.filter_subset _ _
        refine ClosedCircleReidemeisterEquiv.ofBased (GaussReidemeisterEquiv.omega2 ?_)
        refine ⟨fun hm ↦ h₂.1 (hsub hm), fun hm ↦ h₂.2.1 (hsub hm), h₂.2.2.1, h₂.2.2.2.1,
          h₂.2.2.2.2.1, h₂.2.2.2.2.2.1, h₂.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2.1,
          h₂.2.2.2.2.2.2.2.2.1, fun b hb ↦ h₂.2.2.2.2.2.2.2.2.2 b (hsub hb)⟩
      · exact ClosedCircleReidemeisterEquiv.refl _
    | omega3 h₃ => exact parityProjection_eqv_of_isOmega3 h₃
    | @reparam f D₁ hf =>
      have hfil : parityProjection (reparamDiagram f D₁) =
          reparamDiagram f (parityProjection D₁) := by
        rw [parityProjection_def, parityProjection_def, reparamDiagram_def, reparamDiagram_def]
        ext b; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hpb⟩; exact ⟨a, ⟨ha, (hm4 hf a ha).symm.trans hpb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, (hm4 hf a ha).trans hpa⟩
      rw [hfil]
      exact ClosedCircleReidemeisterEquiv.ofBased (GaussReidemeisterEquiv.reparam hf)
  | @cyclicShift pMin pMax D₁ hsh =>
    have hfil : parityProjection (cyclicBasepointShift 0 pMin pMax D₁) =
        cyclicBasepointShift 0 pMin pMax (parityProjection D₁) := by
      rw [parityProjection_def, parityProjection_def, cyclicBasepointShift_def,
        cyclicBasepointShift_def, reparamDiagram_def, reparamDiagram_def]
      ext b; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hpb⟩
        have hinv := hm5 hsh a ha
        rw [cyclicBasepointShift_def, reparamDiagram_def] at hinv
        exact ⟨a, ⟨ha, hinv.symm.trans hpb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
        have hinv := hm5 hsh a ha
        rw [cyclicBasepointShift_def, reparamDiagram_def] at hinv
        exact ⟨⟨a, ha, rfl⟩, hinv.trans hpa⟩
    rw [hfil]
    refine ClosedCircleReidemeisterEquiv.cyclicShift ?_
    rw [parityProjection_def]
    exact ⟨hsh.1.subset (Finset.filter_subset _ _), hsh.2.1,
      fun a ha ↦ hsh.2.2 a (Finset.filter_subset _ _ ha)⟩

/-! ### Part 2: Well-Formedness Invariance Under Closed-`S¹` Reidemeister Equivalence -/

private lemma disjointEndpoints_mk {a b : GaussArrow 1} (ht : a.tailPos ≠ b.tailPos)
    (h1 : a.tailPos ≠ b.headPos) (h2 : a.headPos ≠ b.tailPos) (h3 : a.headPos ≠ b.headPos) :
    a.DisjointEndpoints b := by
  rw [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
    GaussArrow.headEndpoint_def, GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def]
  simp only [ne_eq, Prod.mk.injEq, not_and]
  exact ⟨fun _ ↦ ht, fun _ ↦ h1, fun _ ↦ h2, fun _ ↦ h3⟩

private lemma isWellFormed_insert_of_disjoint {a : GaussArrow 1} {D : GaussDiagram 1}
    (hD : D.IsWellFormed) (hnd : a.IsNonDegenerate) (hd : ∀ b ∈ D, a.DisjointEndpoints b) :
    (insert a D).IsWellFormed := by
  rw [GaussDiagram.isWellFormed_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'; exacts [hnd, hD.isNonDegenerate hx']
  · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact hd y hy'
    · exact (hd x hx').symm
    · exact hD.2 x hx' y hy' hxy

private lemma disjointSegments_ne {a b c d x y : ℕ} (h : DisjointSegments a b c d)
    (hx : x = a ∨ x = b) (hy : y = c ∨ y = d) : x ≠ y := by
  have hx_le : min a b ≤ x ∧ x ≤ max a b := by
    rcases hx with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hy_le : min c d ≤ y ∧ y ≤ max c d := by
    rcases hy with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  rcases h.2.2 with hlt | hlt <;> omega

private lemma avoidsSegment_ne {b : GaussArrow 1} {p q x : ℕ} (h : AvoidsSegment b 0 p q)
    (hx : x = p ∨ x = q) : x ≠ b.tailPos ∧ x ≠ b.headPos := by
  have hx_le : min p q ≤ x ∧ x ≤ max p q := by
    rcases hx with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  have ht := h.1 (Subsingleton.elim _ _)
  have hh := h.2 (Subsingleton.elim _ _)
  exact ⟨by rcases ht with ht | ht <;> omega, by rcases hh with hh | hh <;> omega⟩

private lemma isWellFormed_omega3_side {D₀ : GaussDiagram 1}
    {p₁ q₁ p₂ q₂ p₃ q₃ u₁ u₂ v₂ v₃ w₁ w₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (h12 : DisjointSegments p₁ q₁ p₂ q₂) (h23 : DisjointSegments p₂ q₂ p₃ q₃)
    (h13 : DisjointSegments p₁ q₁ p₃ q₃)
    (hav : ∀ b ∈ D₀, AvoidsSegment b 0 p₁ q₁ ∧ AvoidsSegment b 0 p₂ q₂ ∧ AvoidsSegment b 0 p₃ q₃)
    (hD₀ : D₀.IsWellFormed)
    (hp1 : (u₁ = p₁ ∧ w₁ = q₁) ∨ (u₁ = q₁ ∧ w₁ = p₁))
    (hp2 : (u₂ = p₂ ∧ v₂ = q₂) ∨ (u₂ = q₂ ∧ v₂ = p₂))
    (hp3 : (v₃ = p₃ ∧ w₃ = q₃) ∨ (v₃ = q₃ ∧ w₃ = p₃)) :
    (insert ⟨(0 : Fin 1), u₁, 0, u₂, s₁₂⟩ (insert ⟨0, v₂, 0, v₃, s₂₃⟩
      (insert ⟨0, w₁, 0, w₃, s₁₃⟩ D₀))).IsWellFormed := by
  have hu₁_s1 : u₁ = p₁ ∨ u₁ = q₁ := by rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hw₁_s1 : w₁ = p₁ ∨ w₁ = q₁ := by rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hu₂_s2 : u₂ = p₂ ∨ u₂ = q₂ := by rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hv₂_s2 : v₂ = p₂ ∨ v₂ = q₂ := by rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hv₃_s3 : v₃ = p₃ ∨ v₃ = q₃ := by rcases hp3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hw₃_s3 : w₃ = p₃ ∨ w₃ = q₃ := by rcases hp3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hu₁w₁ : u₁ ≠ w₁ := by
    rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12.1
    · exact h12.1.symm
  have hu₂v₂ : u₂ ≠ v₂ := by
    rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12.2.1
    · exact h12.2.1.symm
  have hv₃w₃ : v₃ ≠ w₃ := by
    rcases hp3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h23.2.1
    · exact h23.2.1.symm
  have hnd (x y : ℕ) (sx : Bool) (hxy : x ≠ y) :
      (⟨(0 : Fin 1), x, 0, y, sx⟩ : GaussArrow 1).IsNonDegenerate :=
    (GaussArrow.isNonDegenerate_iff _).mpr fun h ↦ hxy (congrArg Prod.snd h)
  have h12_13 : (⟨(0 : Fin 1), u₁, 0, u₂, s₁₂⟩ : GaussArrow 1).DisjointEndpoints
      ⟨0, w₁, 0, w₃, s₁₃⟩ :=
    disjointEndpoints_mk hu₁w₁ (disjointSegments_ne h13 hu₁_s1 hw₃_s3)
      (disjointSegments_ne h12.symm hu₂_s2 hw₁_s1) (disjointSegments_ne h23 hu₂_s2 hw₃_s3)
  have h12_23 : (⟨(0 : Fin 1), u₁, 0, u₂, s₁₂⟩ : GaussArrow 1).DisjointEndpoints
      ⟨0, v₂, 0, v₃, s₂₃⟩ :=
    disjointEndpoints_mk (disjointSegments_ne h12 hu₁_s1 hv₂_s2)
      (disjointSegments_ne h13 hu₁_s1 hv₃_s3) hu₂v₂ (disjointSegments_ne h23 hu₂_s2 hv₃_s3)
  have h23_13 : (⟨(0 : Fin 1), v₂, 0, v₃, s₂₃⟩ : GaussArrow 1).DisjointEndpoints
      ⟨0, w₁, 0, w₃, s₁₃⟩ :=
    disjointEndpoints_mk (disjointSegments_ne h12.symm hv₂_s2 hw₁_s1)
      (disjointSegments_ne h23 hv₂_s2 hw₃_s3) (disjointSegments_ne h13.symm hv₃_s3 hw₁_s1) hv₃w₃
  have hbg₁₃ : ∀ b ∈ D₀, (⟨(0 : Fin 1), w₁, 0, w₃, s₁₃⟩ : GaussArrow 1).DisjointEndpoints b :=
    fun b hb ↦ by
      have ha := avoidsSegment_ne (hav b hb).1 hw₁_s1
      have hc := avoidsSegment_ne (hav b hb).2.2 hw₃_s3
      exact disjointEndpoints_mk ha.1 ha.2 hc.1 hc.2
  have hbg₂₃ : ∀ b ∈ D₀, (⟨(0 : Fin 1), v₂, 0, v₃, s₂₃⟩ : GaussArrow 1).DisjointEndpoints b :=
    fun b hb ↦ by
      have ha := avoidsSegment_ne (hav b hb).2.1 hv₂_s2
      have hc := avoidsSegment_ne (hav b hb).2.2 hv₃_s3
      exact disjointEndpoints_mk ha.1 ha.2 hc.1 hc.2
  have hbg₁₂ : ∀ b ∈ D₀, (⟨(0 : Fin 1), u₁, 0, u₂, s₁₂⟩ : GaussArrow 1).DisjointEndpoints b :=
    fun b hb ↦ by
      have ha := avoidsSegment_ne (hav b hb).1 hu₁_s1
      have hc := avoidsSegment_ne (hav b hb).2.1 hu₂_s2
      exact disjointEndpoints_mk ha.1 ha.2 hc.1 hc.2
  refine isWellFormed_insert_of_disjoint (isWellFormed_insert_of_disjoint
    (isWellFormed_insert_of_disjoint hD₀ (hnd _ _ _ (disjointSegments_ne h13 hw₁_s1 hw₃_s3))
      hbg₁₃)
    (hnd _ _ _ (disjointSegments_ne h23 hv₂_s2 hv₃_s3)) fun b hb ↦ ?_)
    (hnd _ _ _ (disjointSegments_ne h12 hu₁_s1 hu₂_s2)) fun b hb ↦ ?_
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact h23_13
    · exact hbg₂₃ b hb'
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact h12_23
    · rcases Finset.mem_insert.mp hb' with rfl | hb''
      · exact h12_13
      · exact hbg₁₂ b hb''

/-- Well-formedness is preserved along any closed-`S¹` Reidemeister equivalence on `1`-component
Gauss diagrams. -/
theorem IsWellFormed.of_closedCircleReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') : D.IsWellFormed ↔ D'.IsWellFormed := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ofBased hb =>
    induction hb with
    | refl => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @omega1 a D₁ h₁ =>
      refine ⟨fun hD₁ ↦ ?_, fun hD₁ ↦ hD₁.subset (Finset.subset_insert _ _)⟩
      rcases h₁ with ⟨_, _, hne, hav⟩
      exact isWellFormed_insert_of_disjoint hD₁
        ((GaussArrow.isNonDegenerate_iff a).mpr fun hp ↦ hne (congrArg Prod.snd hp))
        fun b hb ↦ by
          obtain ⟨hbt, hbh⟩ := hav b hb
          have hbt0 := hbt (Subsingleton.elim _ _); have hbh0 := hbh (Subsingleton.elim _ _)
          exact disjointEndpoints_mk (by omega) (by omega) (by omega) (by omega)
    | @omega2 aPos aNeg D₁ h₂ =>
      refine ⟨fun hD₁ ↦ ?_, fun hD₁ ↦ hD₁.subset (Finset.Subset.trans (Finset.subset_insert _ _)
          (Finset.subset_insert _ _))⟩
      rcases h₂ with ⟨_, _, _, _, _, _, _, _, hds_fn, hav⟩
      have hds := hds_fn (Subsingleton.elim _ _)
      rcases hds with ⟨_, _, _⟩
      have hndP : aPos.IsNonDegenerate := (GaussArrow.isNonDegenerate_iff aPos).mpr fun hp ↦ by
        simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, Prod.mk.injEq] at hp
        omega
      have hndN : aNeg.IsNonDegenerate := (GaussArrow.isNonDegenerate_iff aNeg).mpr fun hp ↦ by
        simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, Prod.mk.injEq] at hp
        omega
      have hbg (b : GaussArrow 1) (hb : b ∈ D₁) :
          aPos.DisjointEndpoints b ∧ aNeg.DisjointEndpoints b := by
        obtain ⟨ht, hh⟩ := hav b hb
        have ht1 := ht.1 (Subsingleton.elim _ _); have ht2 := ht.2 (Subsingleton.elim _ _)
        have hh1 := hh.1 (Subsingleton.elim _ _); have hh2 := hh.2 (Subsingleton.elim _ _)
        exact ⟨disjointEndpoints_mk (by omega) (by omega) (by omega) (by omega),
          disjointEndpoints_mk (by omega) (by omega) (by omega) (by omega)⟩
      refine isWellFormed_insert_of_disjoint (isWellFormed_insert_of_disjoint hD₁ hndN
        fun b hb ↦ (hbg b hb).2) hndP fun b hb ↦ ?_
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact disjointEndpoints_mk (by omega) (by omega) (by omega) (by omega)
      · exact (hbg b hb').1
    | omega3 h₃ =>
      rcases h₃ with ⟨D₀, c₁, c₂, c₃, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃, hrest⟩
      dsimp only at hrest
      have hc1 : c₁ = 0 := Subsingleton.elim _ _; subst hc1
      have hc2 : c₂ = 0 := Subsingleton.elim _ _; subst hc2
      have hc3 : c₃ = 0 := Subsingleton.elim _ _; subst hc3
      rcases hrest with ⟨hD, hD', _, _, _, _, _, _, _, _, _, hds12, hds23, hds13, _, hav⟩
      have h12 := hds12 rfl; have h23 := hds23 rfl; have h13 := hds13 rfl
      have hsub : D₀ ⊆ insert ⟨(0 : Fin 1), p₁, 0, p₂, s₁₂⟩ (insert ⟨0, q₂, 0, q₃, s₂₃⟩
          (insert ⟨0, q₁, 0, p₃, s₁₃⟩ D₀)) :=
        Finset.Subset.trans (Finset.subset_insert _ _)
          (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
      have hsub' : D₀ ⊆ insert ⟨(0 : Fin 1), q₁, 0, q₂, s₁₂⟩ (insert ⟨0, p₂, 0, p₃, s₂₃⟩
          (insert ⟨0, p₁, 0, q₃, s₁₃⟩ D₀)) :=
        Finset.Subset.trans (Finset.subset_insert _ _)
          (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
      rw [hD, hD']
      refine ⟨fun h1 ↦ isWellFormed_omega3_side h12 h23 h13 hav (h1.subset hsub)
          (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
        fun h2 ↦ isWellFormed_omega3_side h12 h23 h13 hav (h2.subset hsub')
          (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)⟩
    | reparam hf => exact (isWellFormed_reparamDiagram_iff (fun i ↦ (hf i).injective) _).symm
  | @cyclicShift pMin pMax D₀ hsh =>
    constructor
    · intro _
      rw [cyclicBasepointShift_def, reparamDiagram_def, GaussDiagram.isWellFormed_iff]
      have hinj_pos : ∀ {x y : ℕ}, pMin ≤ x → x < pMax → pMin ≤ y → y < pMax →
          cyclicShiftCoord (0 : Fin 1) pMin pMax 0 x =
            cyclicShiftCoord (0 : Fin 1) pMin pMax 0 y → x = y := by
        intro x y hx1 hx2 hy1 hy2 heq
        simp only [cyclicShiftCoord_def, true_and] at heq; split_ifs at heq <;> omega
      have hnd (a : GaussArrow 1) (ha : a ∈ D₀) :
          (a.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax)).IsNonDegenerate := by
        have ha_b := hsh.2.2 a ha
        have h1 := ha_b.1 (Subsingleton.elim _ _); have h2 := ha_b.2 (Subsingleton.elim _ _)
        rw [GaussArrow.isNonDegenerate_iff]
        intro heq
        have hp := hinj_pos h1.1 h1.2 h2.1 h2.2 <| by
          have hsnd := congrArg Prod.snd heq
          simpa [GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
            Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0] using hsnd
        exact (GaussArrow.isNonDegenerate_iff a).mp (hsh.1.isNonDegenerate ha)
          (Prod.ext (Subsingleton.elim _ _) hp)
      have hdisj (a b : GaussArrow 1) (ha : a ∈ D₀) (hb : b ∈ D₀) (hab : a ≠ b) :
          (a.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax)).DisjointEndpoints
            (b.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax)) := by
        have ha_b := hsh.2.2 a ha; have hb_b := hsh.2.2 b hb
        have ha1 := ha_b.1 (Subsingleton.elim _ _); have ha2 := ha_b.2 (Subsingleton.elim _ _)
        have hb1 := hb_b.1 (Subsingleton.elim _ _); have hb2 := hb_b.2 (Subsingleton.elim _ _)
        have hd := hsh.1.2 a ha b hb hab
        rw [GaussArrow.disjointEndpoints_iff] at hd ⊢
        simp only [GaussArrow.tailEndpoint_reparam, GaussArrow.headEndpoint_reparam,
          Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0,
          Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0, ne_eq, Prod.mk.injEq,
          true_and] at hd ⊢
        refine ⟨fun heq ↦ hd.1 (Prod.ext (Subsingleton.elim _ _)
              (hinj_pos ha1.1 ha1.2 hb1.1 hb1.2 heq)),
          fun heq ↦ hd.2.1 (Prod.ext (Subsingleton.elim _ _)
              (hinj_pos ha1.1 ha1.2 hb2.1 hb2.2 heq)),
          fun heq ↦ hd.2.2.1 (Prod.ext (Subsingleton.elim _ _)
              (hinj_pos ha2.1 ha2.2 hb1.1 hb1.2 heq)),
          fun heq ↦ hd.2.2.2 (Prod.ext (Subsingleton.elim _ _)
              (hinj_pos ha2.1 ha2.2 hb2.1 hb2.2 heq))⟩
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact hnd a ha
      · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        exact hdisj a b ha hb (fun hab ↦ hxy (by subst hab; rfl))
    · intro _; exact hsh.1

end PaperLib.KnotTheory.Virtual
