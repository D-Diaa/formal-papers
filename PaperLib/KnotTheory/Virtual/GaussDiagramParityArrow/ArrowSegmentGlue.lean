/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowLocalEval

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Finite-Boundary Segment Gluing Factorization

This module proves the finite-boundary tangle gluing factorizations `diagram_segment_factor` and
`arrowStateTerm_segment_factor` for a union `Lset ∪ D₀` of a local crossing set `Lset` lying
strictly inside `m` pairwise disjoint segments `seg` and an exterior crossing set `D₀` avoiding
those segments. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.KnotTheory.Virtual.diagram_segment_factor`: loop-term factorization across local and
  exterior tangles on `Lset ∪ D₀`.
* `PaperLib.KnotTheory.Virtual.arrowStateTerm_segment_factor`: full state-sum term factorization
  across local and exterior tangles on `Lset ∪ D₀`.

## References

* H. A. Dye and L. H. Kauffman, *Virtual crossing number and the arrow polynomial*, J. Knot Theory
  Ramifications **18** (2009), no. 10, 1335--1356.
* L. H. Kauffman, *Virtual knot theory* (1999), European Journal of Combinatorics 20, 663--690,
  doi:10.1006/eujc.1999.0314.
* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Ch. 1, 3, ISBN 978-0-387-98254-0.

## Tags

virtual knot, Gauss diagram, arrow polynomial, tangle gluing, segment factorization
-/

public section

open KnotTheory KnotTheory.Virtual

namespace PaperLib.KnotTheory.Virtual

section LocalSegmentGlue

private abbrev LocGlueVert (D₀ Lset : GaussDiagram 1) (m : ℕ) : Type :=
  (((↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) ⊕ (Fin m × Bool)) ⊕
    (((↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) ⊕ (Fin m × Bool))

private abbrev locGlueAlpha (D₀ Lset : GaussDiagram 1) (m : ℕ)
    (σ_L : Lset → Bool) (σ₀ : D₀ → Bool) :
    Equiv.Perm (LocGlueVert D₀ Lset m) :=
  Equiv.sumCongr (localAlpha Lset m σ_L) (extAlpha D₀ m σ₀)

private noncomputable abbrev locGlueBeta {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) {m : ℕ} (seg : Fin m →
      ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2) :
    Equiv.Perm (LocGlueVert D₀ Lset m) :=
  glueBeta (B := Fin m × Bool)
    (locBeta seg hL hseg hdisj hinside) (extBeta seg hD₀ hseg hdisj hav)

private abbrev locGlueWeight (D₀ Lset : GaussDiagram 1) (m : ℕ)
    (σ_L : Lset → Bool) (σ₀ : D₀ → Bool) : LocGlueVert D₀ Lset m → ℤ :=
  Sum.elim (Sum.elim (localWeight Lset m σ_L) 0) (Sum.elim (extWeight D₀ m σ₀) 0)

private noncomputable def locEmb {D₀ Lset : GaussDiagram 1} {m : ℕ}
    (v : ↥(Lset ∪ D₀) × Bool × Bool) : LocGlueVert D₀ Lset m :=
  if h : v.1.1 ∈ Lset then Sum.inl (Sum.inl (Sum.inl (⟨v.1.1, h⟩, v.2)))
  else Sum.inr (Sum.inl (Sum.inl (⟨v.1.1, (Finset.mem_union.mp v.1.2).resolve_left h⟩, v.2)))

private lemma locEmb_mem_L {D₀ Lset : GaussDiagram 1} {m : ℕ} {v : ↥(Lset ∪ D₀) × Bool × Bool}
    (h : v.1.1 ∈ Lset) :
    locEmb (D₀ := D₀) (m := m) v = Sum.inl (Sum.inl (Sum.inl (⟨v.1.1, h⟩, v.2))) := by
  simp [locEmb, h]

private lemma locEmb_mem_D {D₀ Lset : GaussDiagram 1} {m : ℕ} (hdisj_LD : Disjoint Lset D₀)
    {v : ↥(Lset ∪ D₀) × Bool × Bool} (h : v.1.1 ∈ D₀) :
    locEmb (D₀ := D₀) (Lset := Lset) (m := m) v =
      Sum.inr (Sum.inl (Sum.inl (⟨v.1.1, h⟩, v.2))) := by
  have hn : v.1.1 ∉ Lset := Finset.disjoint_right.mp hdisj_LD h
  simp [locEmb, hn]

private lemma locEmb_injective {D₀ Lset : GaussDiagram 1} {m : ℕ} :
    Function.Injective (locEmb (D₀ := D₀) (Lset := Lset) (m := m)) := by
  intro v₁ v₂ h
  by_cases h1 : v₁.1.1 ∈ Lset <;> by_cases h2 : v₂.1.1 ∈ Lset
  · simp only [locEmb, h1, h2, ↓reduceDIte] at h
    have hsub : ((⟨v₁.1.1, h1⟩ : ↥Lset), v₁.2) = ((⟨v₂.1.1, h2⟩ : ↥Lset), v₂.2) :=
      Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))
    exact Prod.ext (Subtype.ext (congrArg (fun x : ↥Lset × Bool × Bool ↦ x.1.1) hsub))
      (congrArg (fun x : ↥Lset × Bool × Bool ↦ x.2) hsub)
  · simp only [locEmb, h1, h2, ↓reduceDIte] at h; cases h
  · simp only [locEmb, h1, h2, ↓reduceDIte] at h; cases h
  · simp only [locEmb, h1, h2, ↓reduceDIte] at h
    have hsub :
        ((⟨v₁.1.1, (Finset.mem_union.mp v₁.1.2).resolve_left h1⟩ : ↥D₀), v₁.2) =
        ((⟨v₂.1.1, (Finset.mem_union.mp v₂.1.2).resolve_left h2⟩ : ↥D₀), v₂.2) :=
      Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))
    exact Prod.ext (Subtype.ext (congrArg (fun x : ↥D₀ × Bool × Bool ↦ x.1.1) hsub))
      (congrArg (fun x : ↥D₀ × Bool × Bool ↦ x.2) hsub)

private def dirStep (L : List ℕ) (dir : Bool) (x : ℕ) : ℕ :=
  if dir then cycNext L x else cycPrev L x

private def segWalkPos {m : ℕ} (seg : Fin m → ℕ × ℕ) (i : Fin m) (inSeg dir : Bool) : ℕ :=
  if inSeg == dir then (seg i).1 else (seg i).2

private lemma segWalkPos_mem_all {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (i : Fin m) (inSeg dir : Bool) :
    segWalkPos seg i inSeg dir ∈ (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·) := by
  refine (Finset.mem_sort (· ≤ ·)).mpr ?_
  rw [extPosSet_def]
  dsimp only [segWalkPos]
  cases inSeg == dir <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private def segWalkNode {D₀ Lset : GaussDiagram 1} {m : ℕ} (i : Fin m)
    (inSeg dir : Bool) : LocGlueVert D₀ Lset m :=
  if inSeg then Sum.inr (Sum.inr (i, !dir)) else Sum.inl (Sum.inr (i, dir))

private lemma segWalkNode_ne_locEmb {D₀ Lset : GaussDiagram 1} {m : ℕ} (i : Fin m)
    (inSeg dir : Bool) (y : ↥(Lset ∪ D₀) × Bool × Bool) :
    segWalkNode (D₀ := D₀) (Lset := Lset) i inSeg dir ≠ locEmb y := by
  intro h
  by_cases hy : y.1.1 ∈ Lset
  · rw [locEmb_mem_L hy] at h; cases inSeg <;> simp [segWalkNode] at h
  · simp only [locEmb, hy, ↓reduceDIte] at h; cases inSeg <;> simp [segWalkNode] at h

private lemma locGlue_step_seg_inl_inr {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) {m : ℕ} (seg : Fin m →
      ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ_L : Lset → Bool) (σ₀ : D₀ → Bool) (i : Fin m) (d : Bool) :
    locGlueAlpha D₀ Lset m σ_L σ₀
      (locGlueBeta hD₀ hL seg hseg hdisj hav hinside (Sum.inl (Sum.inr (i, d)))) =
      Sum.inr (Sum.inl (Sum.inr (i, d))) := by
  simp [glueBeta_inl_inr, Equiv.sumCongr_apply, extAlpha_inr]

private lemma locGlue_step_seg_inr_inr {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) {m : ℕ} (seg : Fin m →
      ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ_L : Lset → Bool) (σ₀ : D₀ → Bool) (i : Fin m) (d : Bool) :
    locGlueAlpha D₀ Lset m σ_L σ₀
      (locGlueBeta hD₀ hL seg hseg hdisj hav hinside (Sum.inr (Sum.inr (i, d)))) =
      Sum.inl (Sum.inl (Sum.inr (i, d))) := by
  simp [glueBeta_inr_inr, Equiv.sumCongr_apply, localAlpha_inr]

private lemma locGlue_step_inl_inl {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) {m : ℕ} (seg : Fin m →
      ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ_L : Lset → Bool) (σ₀ : D₀ → Bool) (v : (↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) :
    locGlueAlpha D₀ Lset m σ_L σ₀
      (locGlueBeta hD₀ hL seg hseg hdisj hav hinside (Sum.inl (Sum.inl v))) =
      Sum.inl (localAlpha Lset m σ_L (Sum.inl (locBeta seg hL hseg hdisj hinside v))) := by
  simp [glueBeta_inl_inl, Equiv.sumCongr_apply]

private lemma locGlue_step_inr_inl {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) {m : ℕ} (seg : Fin m →
      ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ_L : Lset → Bool) (σ₀ : D₀ → Bool) (v : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) :
    locGlueAlpha D₀ Lset m σ_L σ₀
      (locGlueBeta hD₀ hL seg hseg hdisj hav hinside (Sum.inr (Sum.inl v))) =
      Sum.inr (extAlpha D₀ m σ₀ (Sum.inl (extBeta seg hD₀ hseg hdisj hav v))) := by
  simp [glueBeta_inr_inl, Equiv.sumCongr_apply]

private lemma locEmb_diagramAlpha_inl {D₀ Lset : GaussDiagram 1} {m : ℕ}
    (σ : ↥(Lset ∪ D₀) → Bool) (p' : ↥(Lset ∪ D₀) × Bool) (dir : Bool) (h : p'.1.1 ∈ Lset) :
    let σ_L : Lset → Bool := fun a ↦ σ ⟨a.1, Finset.mem_union_left D₀ a.2⟩
    Sum.inl (localAlpha Lset m σ_L (Sum.inl (Sum.inl (⟨p'.1.1, h⟩, p'.2, !dir)))) =
      locEmb (D₀ := D₀) (m := m) (diagramAlpha (Lset ∪ D₀) σ (p'.1, p'.2, !dir)) := by
  intro σ_L
  rw [localAlpha_inl_inl, diagramAlpha_apply, diagramAlpha_apply]
  rw [locEmb_mem_L (D₀ := D₀) (m := m) h]

private lemma locEmb_diagramAlpha_inr {D₀ Lset : GaussDiagram 1} {m : ℕ}
    (hdisj_LD : Disjoint Lset D₀) (σ : ↥(Lset ∪ D₀) → Bool)
    (p' : ↥(Lset ∪ D₀) × Bool) (dir : Bool) (h : p'.1.1 ∈ D₀) :
    let σ₀ : D₀ → Bool := fun b ↦ σ ⟨b.1, Finset.mem_union_right Lset b.2⟩
    Sum.inr (extAlpha D₀ m σ₀ (Sum.inl (Sum.inl (⟨p'.1.1, h⟩, p'.2, !dir)))) =
      locEmb (D₀ := D₀) (Lset := Lset) (m :=
        m) (diagramAlpha (Lset ∪ D₀) σ (p'.1, p'.2, !dir)) := by
  intro σ₀
  rw [extAlpha_inl_inl, diagramAlpha_apply, diagramAlpha_apply]
  rw [locEmb_mem_D (D₀ := D₀) (Lset := Lset) (m := m) hdisj_LD h]

private lemma loc_step_match_inl {D₀ Lset : GaussDiagram 1}
    (hL : Lset.IsWellFormed) (hD : (Lset ∪ D₀).IsWellFormed)
    {m : ℕ} (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ : ↥(Lset ∪ D₀) → Bool) (tgt : ℕ)
    (htgt_loc : tgt ∈ locPosSet Lset m seg) (htgt_all : tgt ∈ extPosSet (Lset ∪ D₀) m seg)
    (dir : Bool) :
    let σ_L : Lset → Bool := fun a ↦ σ ⟨a.1, Finset.mem_union_left D₀ a.2⟩
    let eAll := allPosEquiv seg hD hseg hdisj hav hinside
    let eLoc := locPosEquiv seg hL hseg hdisj hinside
    let res : (↥Lset × Bool × Bool) ⊕ (Fin m × Bool) := match eLoc.symm ⟨tgt, htgt_loc⟩ with
      | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir)
      | Sum.inr b => Sum.inr b
    (∀ p', eAll.symm ⟨tgt, htgt_all⟩ = Sum.inl p' →
        Sum.inl (localAlpha Lset m σ_L (Sum.inl res)) =
          locEmb (D₀ := D₀) (m := m) (diagramAlpha (Lset ∪ D₀) σ (p'.1, p'.2, !dir))) ∧
    (∀ b, eAll.symm ⟨tgt, htgt_all⟩ = Sum.inr b →
        (Sum.inl (localAlpha Lset m σ_L (Sum.inl res)) : LocGlueVert D₀ Lset m) =
          Sum.inl (Sum.inr b)) := by
  intro σ_L eAll eLoc res
  constructor
  · intro p' hq
    have hp_pos : endptPos (p'.1.1, p'.2) = tgt := by
      have h := (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
      dsimp only at h; rw [extNodePos_inl] at h; exact h
    have hpL : p'.1.1 ∈ Lset :=
      mem_Lset_of_mem_locPosSet seg hseg hav hinside (hp_pos ▸ htgt_loc)
    have hqloc : eLoc.symm ⟨tgt, htgt_loc⟩ = Sum.inl (⟨p'.1.1, hpL⟩, p'.2) :=
      (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ _).mpr
        (by rw [locNodePos_inl]; exact hp_pos)
    dsimp only [res]; rw [hqloc]; dsimp only
    exact locEmb_diagramAlpha_inl σ p' dir hpL
  · rintro ⟨j, dj⟩ hq
    have hj_pos : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) = tgt :=
      (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
    have hqloc : eLoc.symm ⟨tgt, htgt_loc⟩ = Sum.inr (j, dj) :=
      (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ _).mpr <| by
        cases dj
        · rw [locNodePos_inr_false]; rw [extNodePos_inr_false] at hj_pos; exact hj_pos
        · rw [locNodePos_inr_true]; rw [extNodePos_inr_true] at hj_pos; exact hj_pos
    dsimp only [res]; rw [hqloc]; dsimp only
    rw [localAlpha_inl_inr]

private lemma ext_step_match_inl {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hD : (Lset ∪ D₀).IsWellFormed)
    {m : ℕ} (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ : ↥(Lset ∪ D₀) → Bool) (tgt : ℕ)
    (htgt_ext : tgt ∈ extPosSet D₀ m seg) (htgt_all : tgt ∈ extPosSet (Lset ∪ D₀) m seg)
    (dir : Bool) :
    let σ₀ : D₀ → Bool := fun b ↦ σ ⟨b.1, Finset.mem_union_right Lset b.2⟩
    let eAll := allPosEquiv seg hD hseg hdisj hav hinside
    let eExt := extPosEquiv seg hD₀ hseg hdisj hav
    let res : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool) := match eExt.symm ⟨tgt, htgt_ext⟩ with
      | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir)
      | Sum.inr b => Sum.inr b
    (∀ p', eAll.symm ⟨tgt, htgt_all⟩ = Sum.inl p' →
        Sum.inr (extAlpha D₀ m σ₀ (Sum.inl res)) =
          locEmb (D₀ := D₀) (Lset := Lset) (m :=
            m) (diagramAlpha (Lset ∪ D₀) σ (p'.1, p'.2, !dir))) ∧
    (∀ b, eAll.symm ⟨tgt, htgt_all⟩ = Sum.inr b →
        (Sum.inr (extAlpha D₀ m σ₀ (Sum.inl res)) : LocGlueVert D₀ Lset m) =
          Sum.inr (Sum.inr b)) := by
  intro σ₀ eAll eExt res
  have hdisj_LD := disjoint_of_inside_avoids seg hseg hav hinside
  constructor
  · intro p' hq
    have hp_pos : endptPos (p'.1.1, p'.2) = tgt := by
      have h := (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
      dsimp only at h; rw [extNodePos_inl] at h; exact h
    have hpD : p'.1.1 ∈ D₀ :=
      mem_D0_of_mem_extPosSet seg hseg hdisj hav hinside (hp_pos ▸ htgt_ext)
    have hqext : eExt.symm ⟨tgt, htgt_ext⟩ = Sum.inl (⟨p'.1.1, hpD⟩, p'.2) :=
      (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mpr
        (by rw [extNodePos_inl]; exact hp_pos)
    dsimp only [res]; rw [hqext]; dsimp only
    exact locEmb_diagramAlpha_inr hdisj_LD σ p' dir hpD
  · rintro ⟨j, dj⟩ hq
    have hj_pos : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) = tgt :=
      (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
    have hqext : eExt.symm ⟨tgt, htgt_ext⟩ = Sum.inr (j, dj) :=
      (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mpr <| by
        cases dj
        · rw [extNodePos_inr_false]; rw [extNodePos_inr_false] at hj_pos; exact hj_pos
        · rw [extNodePos_inr_true]; rw [extNodePos_inr_true] at hj_pos; exact hj_pos
    dsimp only [res]; rw [hqext]; dsimp only
    rw [extAlpha_inl_inr]

private lemma seg_step_dj_inside {D₀ Lset : GaussDiagram 1}
    {m : ℕ} (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (i : Fin m) (x : ℕ) (hx_mem : x ∈ (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·))
    (dir : Bool) (hx1 : (seg i).1 ≤ x) (hx2 : x ≤ (seg i).2)
    (hx_strict : if dir then x < (seg i).2 else (seg i).1 < x)
    {j : Fin m} {dj : Bool}
    (hj : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) =
      dirStep ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)) dir x) :
    dj = dir := by
  classical
  let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
  have hnd_all := (extPosSet (Lset ∪ D₀) m seg).sort_nodup (· ≤ ·)
  have hsort_all := (extPosSet (Lset ∪ D₀) m seg).pairwise_sort (· ≤ ·)
  have ha_mem : (seg i).1 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_loc <| by
    have h := locNodePos_mem (Lset := Lset) seg (Sum.inr (i, false))
    rwa [locNodePos_inr_false] at h)
  have hb_mem : (seg i).2 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_loc <| by
    have h := locNodePos_mem (Lset := Lset) seg (Sum.inr (i, true))
    rwa [locNodePos_inr_true] at h)
  have hseg_disj : ∀ k, i ≠ k → (seg i).2 < (seg k).1 ∨ (seg k).2 < (seg i).1 := fun k hik ↦ by
    have h := (disjointSegments_iff (seg i).1 (seg i).2 (seg k).1 (seg k).2).mp (hdisj i k hik)
    rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le,
      min_eq_left (hseg k).le, max_eq_right (hseg k).le] at h
    exact h.2.2
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx_strict
    cases dj
    · rfl
    · exfalso
      rw [extNodePos_inr_true] at hj
      dsimp only [dirStep, Bool.false_eq_true, ↓reduceIte] at hj
      have hj2_mem : (seg j).2 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_loc <| by
        have h := locNodePos_mem (Lset := Lset) seg (Sum.inr (j, true))
        rwa [locNodePos_inr_true] at h)
      have hnb := cycPrev_no_lt hsort_all hnd_all hj2_mem hx_mem hj.symm
      have hnb_n := cycNext_no_lt hsort_all hnd_all hj2_mem hx_mem
        (hj.symm ▸ cycNext_cycPrev hnd_all hx_mem)
      by_cases hlt : (seg j).2 < x
      · by_cases hij : i = j
        · subst hij; omega
        · have hdj := hseg_disj j hij
          have hi := hseg i; have hjj := hseg j
          exact hnb.1 hlt (seg i).1 ha_mem ⟨by omega, hx_strict⟩
      · have hle := (hnb_n.2 (Nat.le_of_not_lt hlt) (seg i).1 ha_mem).1; omega
  · simp only [↓reduceIte] at hx_strict
    cases dj
    · exfalso
      rw [extNodePos_inr_false] at hj
      dsimp only [dirStep, ↓reduceIte] at hj
      have hj1_mem : (seg j).1 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_loc <| by
        have h := locNodePos_mem (Lset := Lset) seg (Sum.inr (j, false))
        rwa [locNodePos_inr_false] at h)
      have hnb := cycNext_no_lt hsort_all hnd_all hx_mem hj1_mem hj.symm
      by_cases hlt : x < (seg j).1
      · by_cases hij : i = j
        · subst hij; omega
        · have hdj := hseg_disj j hij
          have hi := hseg i; have hjj := hseg j
          exact hnb.1 hlt (seg i).2 hb_mem ⟨hx_strict, by omega⟩
      · have hle := (hnb.2 (Nat.le_of_not_lt hlt) (seg i).2 hb_mem).2; omega
    · rfl

private lemma seg_step_dj_outside {D₀ Lset : GaussDiagram 1}
    {m : ℕ} (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (x : ℕ) (hx_mem : x ∈ (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)) (dir : Bool)
    (hx_out : ∀ k : Fin m, if dir then x < (seg k).1 ∨ (seg k).2 ≤ x
      else x ≤ (seg k).1 ∨ (seg k).2 < x)
    {j : Fin m} {dj : Bool}
    (hj : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) =
      dirStep ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)) dir x) :
    dj = !dir := by
  classical
  let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
  have hnd_all := (extPosSet (Lset ∪ D₀) m seg).sort_nodup (· ≤ ·)
  have hsort_all := (extPosSet (Lset ∪ D₀) m seg).pairwise_sort (· ≤ ·)
  have hj1_mem : (seg j).1 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_loc <| by
    have h := locNodePos_mem (Lset := Lset) seg (Sum.inr (j, false))
    rwa [locNodePos_inr_false] at h)
  have hj2_mem : (seg j).2 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_loc <| by
    have h := locNodePos_mem (Lset := Lset) seg (Sum.inr (j, true))
    rwa [locNodePos_inr_true] at h)
  cases dir
  · cases dj
    · exfalso
      rw [extNodePos_inr_false] at hj
      dsimp only [dirStep, Bool.false_eq_true, ↓reduceIte] at hj
      have hnb := cycPrev_no_lt hsort_all hnd_all hj1_mem hx_mem hj.symm
      have hxj := hx_out j; simp only [Bool.false_eq_true, ↓reduceIte] at hxj
      have hjj := hseg j
      by_cases hlt : (seg j).1 < x
      · exact hnb.1 hlt (seg j).2 hj2_mem ⟨hjj, by omega⟩
      · have hle := hnb.2 (Nat.le_of_not_lt hlt) (seg j).2 hj2_mem; omega
    · rfl
  · cases dj
    · rfl
    · exfalso
      rw [extNodePos_inr_true] at hj
      dsimp only [dirStep, ↓reduceIte] at hj
      have hnb := cycNext_no_lt hsort_all hnd_all hx_mem hj2_mem hj.symm
      have hxj := hx_out j; simp only [↓reduceIte] at hxj
      have hjj := hseg j
      by_cases hlt : x < (seg j).2
      · exact hnb.1 hlt (seg j).1 hj1_mem ⟨by omega, hjj⟩
      · have hle := (hnb.2 (Nat.le_of_not_lt hlt) (seg j).1 hj1_mem).1; omega

private lemma segWalkNode_step2 {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) (hD : (Lset ∪ D₀).IsWellFormed)
    {m : ℕ} (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ : ↥(Lset ∪ D₀) → Bool) (i : Fin m) (inSeg dir : Bool) :
    let σ_L : Lset → Bool := fun a ↦ σ ⟨a.1, Finset.mem_union_left D₀ a.2⟩
    let σ₀ : D₀ → Bool := fun b ↦ σ ⟨b.1, Finset.mem_union_right Lset b.2⟩
    let stepU := fun z ↦ locGlueAlpha D₀ Lset m σ_L σ₀
      (locGlueBeta hD₀ hL seg hseg hdisj hav hinside z)
    let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
    let eAll := allPosEquiv seg hD hseg hdisj hav hinside
    let tgt := dirStep L_all dir (segWalkPos seg i inSeg dir)
    let htgt : tgt ∈ L_all := by
      have hp : segWalkPos seg i inSeg dir ∈ L_all := segWalkPos_mem_all seg i inSeg dir
      cases dir <;> [exact cycPrev_mem hp; exact cycNext_mem hp]
    locGlueWeight D₀ Lset m σ_L σ₀ (segWalkNode i inSeg dir) = 0 ∧
    (∀ y, segWalkNode (D₀ := D₀) (Lset := Lset) i inSeg dir ≠ locEmb y) ∧
    locGlueWeight D₀ Lset m σ_L σ₀ (stepU (segWalkNode i inSeg dir)) = 0 ∧
    (∀ y, stepU (segWalkNode (D₀ := D₀) (Lset := Lset) i inSeg dir) ≠ locEmb y) ∧
    match eAll.symm ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ with
    | Sum.inl p' => stepU^[2] (segWalkNode i inSeg dir) =
        locEmb (diagramAlpha (Lset ∪ D₀) σ (p'.1, p'.2, !dir))
    | Sum.inr (j, dj) => dj = !((!inSeg) == dir) ∧
        segWalkPos seg j (!inSeg) dir = tgt ∧
        stepU^[2] (segWalkNode i inSeg dir) = segWalkNode j (!inSeg) dir := by
  classical
  intro σ_L σ₀ stepU L_all eAll tgt htgt
  cases inSeg
  · have h1 : stepU (segWalkNode i false dir) = Sum.inr (Sum.inl (Sum.inr (i, dir))) := by
      dsimp only [stepU]
      exact locGlue_step_seg_inl_inr hD₀ hL seg hseg hdisj hav hinside σ_L σ₀ i dir
    have hw0 : locGlueWeight D₀ Lset m σ_L σ₀ (segWalkNode i false dir) = 0 := rfl
    have hw1 : locGlueWeight D₀ Lset m σ_L σ₀ (stepU (segWalkNode i false dir)) = 0 := by
      rw [h1]; exact extWeight_inr D₀ m σ₀ (i, dir)
    have hne1 : ∀ y, stepU (segWalkNode (D₀ := D₀) (Lset := Lset) i false dir) ≠ locEmb y := by
      intro y h; rw [h1] at h
      by_cases hy : y.1.1 ∈ Lset
      · rw [locEmb_mem_L hy] at h; cases h
      · simp only [locEmb, hy, ↓reduceDIte] at h; cases h
    refine ⟨hw0, segWalkNode_ne_locEmb i false dir, hw1, hne1, ?_⟩
    have h2 : stepU^[2] (segWalkNode i false dir) =
        Sum.inr (extAlpha D₀ m σ₀ (Sum.inl (extBeta seg hD₀ hseg hdisj hav (Sum.inr (i,
          dir))))) := by
      rw [show (2 : ℕ) = 1 + 1 by omega, Function.iterate_add_apply, Function.iterate_one, h1]
      dsimp only [stepU]
      exact locGlue_step_inr_inl hD₀ hL seg hseg hdisj hav hinside σ_L σ₀ (Sum.inr (i, dir))
    have hlo_ext : (seg i).1 ∈ extPosSet D₀ m seg := by
      have h := extNodePos_mem (D₀ := D₀) seg (Sum.inr (i, false))
      rwa [extNodePos_inr_false] at h
    have hhi_ext : (seg i).2 ∈ extPosSet D₀ m seg := by
      have h := extNodePos_mem (D₀ := D₀) seg (Sum.inr (i, true))
      rwa [extNodePos_inr_true] at h
    have htgt_eq : (if dir then cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) (seg i).2
        else cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) (seg i).1) = tgt := by
      cases dir
      · exact cycPrev_ext_eq_all seg hseg hdisj hav hinside hlo_ext fun j h ↦ by
          have heq := extNodePos_injective seg hD₀ hseg hdisj hav
            (a₁ := Sum.inr (i, false)) (a₂ := Sum.inr (j, true))
            (by rw [extNodePos_inr_false, extNodePos_inr_true]; exact h)
          cases heq
      · exact cycNext_ext_eq_all seg hseg hdisj hav hinside hhi_ext fun j h ↦ by
          have heq := extNodePos_injective seg hD₀ hseg hdisj hav
            (a₁ := Sum.inr (i, true)) (a₂ := Sum.inr (j, false))
            (by rw [extNodePos_inr_true, extNodePos_inr_false]; exact h)
          cases heq
    have htgt_ext : tgt ∈ extPosSet D₀ m seg := by
      rw [← htgt_eq]; cases dir
      · exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr hlo_ext))
      · exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr hhi_ext))
    have hβ := extBeta_inr seg hD₀ hseg hdisj hav i dir
    dsimp only at hβ
    have hsub : ∀ hpf,
        (⟨if dir then cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) (seg i).2
          else cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) (seg i).1, hpf⟩ :
          ↥(extPosSet D₀ m seg)) = ⟨tgt, htgt_ext⟩ := fun _ ↦ Subtype.ext htgt_eq
    have hβ' : extBeta seg hD₀ hseg hdisj hav (Sum.inr (i, dir)) =
        match (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, htgt_ext⟩ with
        | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir)
        | Sum.inr b => Sum.inr b :=
      hβ.trans (congrArg (fun q ↦ match (extPosEquiv seg hD₀ hseg hdisj hav).symm q with
        | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir) | Sum.inr b => Sum.inr b) (hsub _))
    have hm := ext_step_match_inl hD₀ hD seg hseg hdisj hav hinside σ tgt htgt_ext
      ((Finset.mem_sort (· ≤ ·)).mp htgt) dir
    rw [h2, hβ']
    rcases hq : eAll.symm ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ with p' | ⟨j, dj⟩
    · exact hm.1 p' hq
    · have hj : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) = tgt :=
        (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
      have hdj : dj = !dir := by
        refine seg_step_dj_outside seg hseg (segWalkPos seg i false dir)
          (segWalkPos_mem_all seg i false dir) dir (fun k ↦ ?_) hj
        by_cases hik : i = k
        · subst hik; cases dir <;> simp [segWalkPos]
        · have h := (disjointSegments_iff (seg i).1 (seg i).2 (seg k).1 (seg k).2).mp
            (hdisj i k hik)
          rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le,
            min_eq_left (hseg k).le, max_eq_right (hseg k).le] at h
          have hi := hseg i; have hk := hseg k
          cases dir <;> simp [segWalkPos] <;> omega
      refine ⟨by cases dir <;> simp [hdj], ?_, ?_⟩
      · rw [← hj, hdj]; cases dir <;> simp [segWalkPos, extNodePos_inr_true, extNodePos_inr_false]
      · rw [hm.2 (j, dj) hq]; cases dir <;> simp [hdj, segWalkNode]
  · have h1 : stepU (segWalkNode i true dir) = Sum.inl (Sum.inl (Sum.inr (i, !dir))) := by
      dsimp only [stepU]
      exact locGlue_step_seg_inr_inr hD₀ hL seg hseg hdisj hav hinside σ_L σ₀ i (!dir)
    have hw0 : locGlueWeight D₀ Lset m σ_L σ₀ (segWalkNode i true dir) = 0 := rfl
    have hw1 : locGlueWeight D₀ Lset m σ_L σ₀ (stepU (segWalkNode i true dir)) = 0 := by
      rw [h1]; exact localWeight_inr Lset m σ_L (i, !dir)
    have hne1 : ∀ y, stepU (segWalkNode (D₀ := D₀) (Lset := Lset) i true dir) ≠ locEmb y := by
      intro y h; rw [h1] at h
      by_cases hy : y.1.1 ∈ Lset
      · rw [locEmb_mem_L hy] at h; cases h
      · simp only [locEmb, hy, ↓reduceDIte] at h; cases h
    refine ⟨hw0, segWalkNode_ne_locEmb i true dir, hw1, hne1, ?_⟩
    have h2 : stepU^[2] (segWalkNode i true dir) =
        Sum.inl (localAlpha Lset m σ_L (Sum.inl (locBeta seg hL hseg hdisj hinside
          (Sum.inr (i, !dir))))) := by
      rw [show (2 : ℕ) = 1 + 1 by omega, Function.iterate_add_apply, Function.iterate_one, h1]
      dsimp only [stepU]
      exact locGlue_step_inl_inl hD₀ hL seg hseg hdisj hav hinside σ_L σ₀ (Sum.inr (i, !dir))
    have hlo_loc : (seg i).1 ∈ locPosSet Lset m seg := by
      have h := locNodePos_mem (Lset := Lset) seg (Sum.inr (i, false))
      rwa [locNodePos_inr_false] at h
    have hhi_loc : (seg i).2 ∈ locPosSet Lset m seg := by
      have h := locNodePos_mem (Lset := Lset) seg (Sum.inr (i, true))
      rwa [locNodePos_inr_true] at h
    have htgt_eq : (if !dir then cycPrev ((locPosSet Lset m seg).sort (· ≤ ·)) (seg i).2
        else cycNext ((locPosSet Lset m seg).sort (· ≤ ·)) (seg i).1) = tgt := by
      cases dir
      · exact cycPrev_loc_eq_all seg hseg hav hinside hhi_loc fun j h ↦ by
          have heq := locNodePos_injective seg hL hseg hdisj hinside
            (a₁ := Sum.inr (i, true)) (a₂ := Sum.inr (j, false))
            (by rw [locNodePos_inr_true, locNodePos_inr_false]; exact h)
          cases heq
      · exact cycNext_loc_eq_all seg hseg hav hinside hlo_loc fun j h ↦ by
          have heq := locNodePos_injective seg hL hseg hdisj hinside
            (a₁ := Sum.inr (i, false)) (a₂ := Sum.inr (j, true))
            (by rw [locNodePos_inr_false, locNodePos_inr_true]; exact h)
          cases heq
    have htgt_loc : tgt ∈ locPosSet Lset m seg := by
      rw [← htgt_eq]; cases dir
      · exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr hhi_loc))
      · exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr hlo_loc))
    have hβ := locBeta_inr seg hL hseg hdisj hinside i (!dir)
    dsimp only at hβ
    have hsub : ∀ hpf,
        (⟨if !dir then cycPrev ((locPosSet Lset m seg).sort (· ≤ ·)) (seg i).2
          else cycNext ((locPosSet Lset m seg).sort (· ≤ ·)) (seg i).1, hpf⟩ :
          ↥(locPosSet Lset m seg)) = ⟨tgt, htgt_loc⟩ := fun _ ↦ Subtype.ext htgt_eq
    have hβ' : locBeta seg hL hseg hdisj hinside (Sum.inr (i, !dir)) =
        match (locPosEquiv seg hL hseg hdisj hinside).symm ⟨tgt, htgt_loc⟩ with
        | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir)
        | Sum.inr b => Sum.inr b :=
      hβ.trans (congrArg (fun q ↦ match (locPosEquiv seg hL hseg hdisj hinside).symm q with
        | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir) | Sum.inr b => Sum.inr b) (hsub _))
    have hm := loc_step_match_inl hL hD seg hseg hdisj hav hinside σ tgt htgt_loc
      ((Finset.mem_sort (· ≤ ·)).mp htgt) dir
    rw [h2, hβ']
    rcases hq : eAll.symm ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ with p' | ⟨j, dj⟩
    · exact hm.1 p' hq
    · have hj : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) = tgt :=
        (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
      have hdj : dj = dir :=
        seg_step_dj_inside seg hseg hdisj i (segWalkPos seg i true dir)
          (segWalkPos_mem_all seg i true dir) dir
          (by cases dir <;> simp [segWalkPos, (hseg i).le])
          (by cases dir <;> simp [segWalkPos, (hseg i).le])
          (by cases dir <;> simp [segWalkPos, hseg i]) hj
      refine ⟨by cases dir <;> simp [hdj], ?_, ?_⟩
      · rw [← hj, hdj]; cases dir <;> simp [segWalkPos, extNodePos_inr_false, extNodePos_inr_true]
      · rw [hm.2 (j, dj) hq]; cases dir <;> simp [hdj, segWalkNode]

private lemma seg_walk_spec {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) (hD : (Lset ∪ D₀).IsWellFormed)
    {m : ℕ} (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ : ↥(Lset ∪ D₀) → Bool) (dir : Bool) :
    let σ_L : Lset → Bool := fun a ↦ σ ⟨a.1, Finset.mem_union_left D₀ a.2⟩
    let σ₀ : D₀ → Bool := fun b ↦ σ ⟨b.1, Finset.mem_union_right Lset b.2⟩
    let stepU := fun z ↦ locGlueAlpha D₀ Lset m σ_L σ₀
      (locGlueBeta hD₀ hL seg hseg hdisj hav hinside z)
    let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
    let P_D : ℕ → Bool := fun x ↦ decide (x ∈ componentPositions (Lset ∪ D₀) 0)
    ∀ (t : ℕ) (i : Fin m) (inSeg : Bool), 1 ≤ t →
      (∀ k, 1 ≤ k → k < t → P_D ((dirStep L_all dir)^[k] (segWalkPos seg i inSeg dir)) = false) →
      P_D ((dirStep L_all dir)^[t] (segWalkPos seg i inSeg dir)) = true →
      ∃ p' : ↥(Lset ∪ D₀) × Bool,
        endptPos (p'.1.1, p'.2) = (dirStep L_all dir)^[t] (segWalkPos seg i inSeg dir) ∧
        (∀ s, s < 2 * t → locGlueWeight D₀ Lset m σ_L σ₀
          (stepU^[s] (segWalkNode i inSeg dir)) = 0 ∧
          ∀ y, stepU^[s] (segWalkNode (D₀ := D₀) (Lset := Lset) i inSeg dir) ≠ locEmb y) ∧
        stepU^[2 * t] (segWalkNode i inSeg dir) =
          locEmb (diagramAlpha (Lset ∪ D₀) σ (p'.1, p'.2, !dir)) := by
  classical
  intro σ_L σ₀ stepU L_all P_D t
  let eAll := allPosEquiv seg hD hseg hdisj hav hinside
  induction t with
  | zero => intro _ _ ht; omega
  | succ t ih =>
    intro i inSeg _ hbad hhit
    have hst := segWalkNode_step2 hD₀ hL hD seg hseg hdisj hav hinside σ i inSeg dir
    rcases hst with ⟨hw0, hne0, hw1, hne1, hmatch⟩
    have htgt_mem : dirStep L_all dir (segWalkPos seg i inSeg dir) ∈ L_all := by
      have hp : segWalkPos seg i inSeg dir ∈ L_all := segWalkPos_mem_all seg i inSeg dir
      cases dir <;> [exact cycPrev_mem hp; exact cycNext_mem hp]
    rcases hq : eAll.symm ⟨dirStep L_all dir (segWalkPos seg i inSeg dir),
        (Finset.mem_sort (· ≤ ·)).mp htgt_mem⟩ with p' | ⟨j, dj⟩
    · rw [hq] at hmatch
      have hp'_pos : endptPos (p'.1.1, p'.2) =
          dirStep L_all dir (segWalkPos seg i inSeg dir) := by
        have h := (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
        dsimp only at h; rw [extNodePos_inl] at h; exact h
      have ht0 : t = 0 := by
        by_contra hne
        have h1bad := hbad 1 le_rfl (by omega)
        dsimp only [P_D] at h1bad
        rw [Function.iterate_one, ← hp'_pos,
          decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at h1bad
        cases h1bad
      subst ht0
      refine ⟨p', by rw [Function.iterate_one]; exact hp'_pos, fun s hs ↦ ?_, hmatch⟩
      interval_cases s
      · exact ⟨hw0, hne0⟩
      · rw [Function.iterate_one]; exact ⟨hw1, hne1⟩
    · rw [hq] at hmatch
      rcases hmatch with ⟨_, hj_pos, hj_step⟩
      have ht_pos : 1 ≤ t := by
        by_contra hlt
        have ht0 : t = 0 := by omega
        subst ht0
        dsimp only [P_D] at hhit
        rw [Function.iterate_one] at hhit
        have hnot_mem : dirStep L_all dir (segWalkPos seg i inSeg dir) ∉
            componentPositions (Lset ∪ D₀) 0 := by
          intro hmem
          have hpos : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) =
              dirStep L_all dir (segWalkPos seg i inSeg dir) :=
            (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
          have heq := allNodePos_injective seg hD hseg hdisj hav hinside
            (a₁ := Sum.inl ((posEquiv hD).symm ⟨_, hmem⟩)) (a₂ := Sum.inr (j, dj))
            (by rw [extNodePos_inl, endptPos_posEquiv_symm]; exact hpos.symm)
          cases heq
        rw [decide_eq_false hnot_mem] at hhit; cases hhit
      have hsh : ∀ k, (dirStep L_all dir)^[k + 1] (segWalkPos seg i inSeg dir) =
          (dirStep L_all dir)^[k] (segWalkPos seg j (!inSeg) dir) := fun k ↦ by
        rw [Function.iterate_add_apply, Function.iterate_one, hj_pos]
      obtain ⟨p', hp'1, hp'2, hp'3⟩ := ih j (!inSeg) ht_pos
        (fun k hk1 hk2 ↦ by rw [← hsh k]; exact hbad (k + 1) (by omega) (by omega))
        (by rw [← hsh t]; exact hhit)
      refine ⟨p', by rw [← hsh t] at hp'1; exact hp'1, fun s hs ↦ ?_, ?_⟩
      · by_cases hs2 : s < 2
        · interval_cases s
          · exact ⟨hw0, hne0⟩
          · rw [Function.iterate_one]; exact ⟨hw1, hne1⟩
        · rw [show s = (s - 2) + 2 by omega, Function.iterate_add_apply, hj_step]
          exact hp'2 (s - 2) (by omega)
      · rw [show 2 * (t + 1) = 2 * t + 2 by omega, Function.iterate_add_apply, hj_step]
        exact hp'3

private lemma local_step_V_spec {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) (hD : (Lset ∪ D₀).IsWellFormed)
    {m : ℕ} (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ : ↥(Lset ∪ D₀) → Bool) :
    let σ_L : Lset → Bool := fun a ↦ σ ⟨a.1, Finset.mem_union_left D₀ a.2⟩
    let σ₀ : D₀ → Bool := fun b ↦ σ ⟨b.1, Finset.mem_union_right Lset b.2⟩
    let stepU := fun z ↦ locGlueAlpha D₀ Lset m σ_L σ₀
      (locGlueBeta hD₀ hL seg hseg hdisj hav hinside z)
    ∀ v : ↥(Lset ∪ D₀) × Bool × Bool, ∃ k ≥ 1,
      (∀ j, 1 ≤ j → j < k → ∀ y, stepU^[j] (locEmb v) ≠ locEmb y) ∧
      stepU^[k] (locEmb v) = locEmb (diagramAlpha (Lset ∪ D₀) σ (diagramBeta hD v)) ∧
      (∑ j ∈ Finset.range k, locGlueWeight D₀ Lset m σ_L σ₀ (stepU^[j] (locEmb v))) =
        diagramWeight (Lset ∪ D₀) σ v := by
  classical
  intro σ_L σ₀ stepU ⟨a, ih, dir⟩
  have hdisj_LD := disjoint_of_inside_avoids seg hseg hav hinside
  let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
  let L_D := (componentPositions (Lset ∪ D₀) 0).sort (· ≤ ·)
  have hnd_all := (extPosSet (Lset ∪ D₀) m seg).sort_nodup (· ≤ ·)
  let P_D : ℕ → Bool := fun x ↦ decide (x ∈ componentPositions (Lset ∪ D₀) 0)
  let p := endptPos (a.1, ih)
  have hp_all : p ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (extPosSet_def (Lset ∪ D₀) m seg ▸
    Finset.mem_union_left _ (Finset.mem_union_left _ (endptPos_mem_componentPositions a ih)))
  have hPx : P_D p = true := decide_eq_true (endptPos_mem_componentPositions a ih)
  have hprev_eq : dirStep L_all false = cycPrev L_all := funext fun _ ↦ rfl
  have hnext_eq : dirStep L_all true = cycNext L_all := funext fun _ ↦ rfl
  have hreach : ∃ k_L ≥ 1,
      (∀ j, 1 ≤ j → j < k_L → P_D ((dirStep L_all dir)^[j] p) = false) ∧
      (dirStep L_all dir)^[k_L] p = dirStep L_D dir p := by
    cases dir
    · rw [hprev_eq]; change ∃ k_L ≥ 1, _ ∧ (cycPrev L_all)^[k_L] p = cycPrev L_D p
      dsimp only [L_D]; rw [L_D_eq_filter D₀ Lset m seg]
      exact cycPrev_filter_reach hnd_all P_D hp_all hPx
    · rw [hnext_eq]; change ∃ k_L ≥ 1, _ ∧ (cycNext L_all)^[k_L] p = cycNext L_D p
      dsimp only [L_D]; rw [L_D_eq_filter D₀ Lset m seg]
      exact cycNext_filter_reach hnd_all P_D hp_all hPx
  obtain ⟨k_L, hkL1, hLbad, hLhit⟩ := hreach
  let eAll := allPosEquiv seg hD hseg hdisj hav hinside
  have htgt_mem : dirStep L_all dir p ∈ L_all := by
    cases dir <;> [exact cycPrev_mem hp_all; exact cycNext_mem hp_all]
  have hstep1_base : ∃ (_w0 : locGlueWeight D₀ Lset m σ_L σ₀ (locEmb (a, ih, dir)) =
      diagramWeight (Lset ∪ D₀) σ (a, ih, dir)),
      match eAll.symm ⟨dirStep L_all dir p, (Finset.mem_sort (· ≤ ·)).mp htgt_mem⟩ with
      | Sum.inl p' => stepU^[1] (locEmb (a, ih, dir)) =
          locEmb (diagramAlpha (Lset ∪ D₀) σ (p'.1, p'.2, !dir))
      | Sum.inr (j, dj) => ∃ inSeg₀ : Bool, dj = !(inSeg₀ == dir) ∧
          segWalkPos seg j inSeg₀ dir = dirStep L_all dir p ∧
          stepU^[1] (locEmb (a, ih, dir)) = segWalkNode j inSeg₀ dir := by
    by_cases haL : a.1 ∈ Lset
    · have hw0 : locGlueWeight D₀ Lset m σ_L σ₀ (locEmb (a, ih, dir)) =
          diagramWeight (Lset ∪ D₀) σ (a, ih, dir) := by
        rw [locEmb_mem_L haL]; simp only [locGlueWeight, Sum.elim_inl, localWeight_inl]
        simp only [diagramWeight_apply]; rfl
      refine ⟨hw0, ?_⟩
      have h1 : stepU^[1] (locEmb (a, ih, dir)) =
          Sum.inl (localAlpha Lset m σ_L (Sum.inl (locBeta seg hL hseg hdisj hinside
            (Sum.inl (⟨a.1, haL⟩, ih, dir))))) := by
        rw [Function.iterate_one, locEmb_mem_L haL]
        dsimp only [stepU]
        exact locGlue_step_inl_inl hD₀ hL seg hseg hdisj hav hinside σ_L σ₀
          (Sum.inl (⟨a.1, haL⟩, ih, dir))
      have hp_loc : p ∈ locPosSet Lset m seg := by
        have h := locNodePos_mem (Lset := Lset) seg (Sum.inl (⟨a.1, haL⟩, ih))
        rwa [locNodePos_inl] at h
      have htgt_eq : (if dir then cycNext ((locPosSet Lset m seg).sort (· ≤ ·)) p
          else cycPrev ((locPosSet Lset m seg).sort (· ≤ ·)) p) = dirStep L_all dir p := by
        cases dir
        · exact cycPrev_loc_eq_all seg hseg hav hinside hp_loc fun j h ↦ by
            have heq := locNodePos_injective seg hL hseg hdisj hinside
              (a₁ := Sum.inl (⟨a.1, haL⟩, ih)) (a₂ := Sum.inr (j, false))
              (by rw [locNodePos_inl, locNodePos_inr_false]; exact h)
            cases heq
        · exact cycNext_loc_eq_all seg hseg hav hinside hp_loc fun j h ↦ by
            have heq := locNodePos_injective seg hL hseg hdisj hinside
              (a₁ := Sum.inl (⟨a.1, haL⟩, ih)) (a₂ := Sum.inr (j, true))
              (by rw [locNodePos_inl, locNodePos_inr_true]; exact h)
            cases heq
      have htgt_loc : dirStep L_all dir p ∈ locPosSet Lset m seg := by
        rw [← htgt_eq]; cases dir
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr hp_loc))
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr hp_loc))
      have hβ := locBeta_inl seg hL hseg hdisj hinside ⟨a.1, haL⟩ ih dir
      dsimp only at hβ
      have hsub : ∀ hpf,
          (⟨if dir then cycNext ((locPosSet Lset m seg).sort (· ≤ ·)) (endptPos (a.1, ih))
            else cycPrev ((locPosSet Lset m seg).sort (· ≤ ·)) (endptPos (a.1, ih)), hpf⟩ :
            ↥(locPosSet Lset m seg)) = ⟨dirStep L_all dir p, htgt_loc⟩ :=
        fun _ ↦ Subtype.ext htgt_eq
      have hβ' : locBeta seg hL hseg hdisj hinside (Sum.inl (⟨a.1, haL⟩, ih, dir)) =
          match (locPosEquiv seg hL hseg hdisj hinside).symm ⟨dirStep L_all dir p, htgt_loc⟩ with
          | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir)
          | Sum.inr b => Sum.inr b :=
        hβ.trans (congrArg (fun q ↦ match (locPosEquiv seg hL hseg hdisj hinside).symm q with
          | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir) | Sum.inr b => Sum.inr b) (hsub _))
      have hm := loc_step_match_inl hL hD seg hseg hdisj hav hinside σ (dirStep L_all dir p)
        htgt_loc ((Finset.mem_sort (· ≤ ·)).mp htgt_mem) dir
      rw [h1, hβ']
      rcases hq : eAll.symm ⟨dirStep L_all dir p, (Finset.mem_sort (· ≤ ·)).mp htgt_mem⟩ with
          p' | ⟨j, dj⟩
      · exact hm.1 p' hq
      · have hj : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) = dirStep L_all dir p :=
          (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
        obtain ⟨i, hi1, hi2⟩ := hinside a.1 haL ih
        have hdj : dj = dir :=
          seg_step_dj_inside seg hseg hdisj i p hp_all dir hi1.le hi2.le
            (by cases dir <;> assumption) hj
        refine ⟨false, by cases dir <;> simp [hdj], ?_, ?_⟩
        · rw [← hj, hdj]; cases dir <;> simp [segWalkPos, extNodePos_inr_false, extNodePos_inr_true]
        · rw [hm.2 (j, dj) hq]; cases dir <;> simp [hdj, segWalkNode]
    · have haD : a.1 ∈ D₀ := (Finset.mem_union.mp a.2).resolve_left haL
      have hw0 : locGlueWeight D₀ Lset m σ_L σ₀ (locEmb (a, ih, dir)) =
          diagramWeight (Lset ∪ D₀) σ (a, ih, dir) := by
        rw [locEmb_mem_D hdisj_LD haD]
        simp only [locGlueWeight, Sum.elim_inr, Sum.elim_inl, extWeight_inl, diagramWeight_apply]
        rfl
      refine ⟨hw0, ?_⟩
      have h1 : stepU^[1] (locEmb (a, ih, dir)) =
          Sum.inr (extAlpha D₀ m σ₀ (Sum.inl (extBeta seg hD₀ hseg hdisj hav
            (Sum.inl (⟨a.1, haD⟩, ih, dir))))) := by
        rw [Function.iterate_one, locEmb_mem_D hdisj_LD haD]
        dsimp only [stepU]
        exact locGlue_step_inr_inl hD₀ hL seg hseg hdisj hav hinside σ_L σ₀
          (Sum.inl (⟨a.1, haD⟩, ih, dir))
      have hp_ext : p ∈ extPosSet D₀ m seg := by
        have h := extNodePos_mem (D₀ := D₀) seg (Sum.inl (⟨a.1, haD⟩, ih))
        rwa [extNodePos_inl] at h
      have htgt_eq : (if dir then cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) p
          else cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) p) = dirStep L_all dir p := by
        cases dir
        · exact cycPrev_ext_eq_all seg hseg hdisj hav hinside hp_ext fun j h ↦ by
            have heq := extNodePos_injective seg hD₀ hseg hdisj hav
              (a₁ := Sum.inl (⟨a.1, haD⟩, ih)) (a₂ := Sum.inr (j, true))
              (by rw [extNodePos_inl, extNodePos_inr_true]; exact h)
            cases heq
        · exact cycNext_ext_eq_all seg hseg hdisj hav hinside hp_ext fun j h ↦ by
            have heq := extNodePos_injective seg hD₀ hseg hdisj hav
              (a₁ := Sum.inl (⟨a.1, haD⟩, ih)) (a₂ := Sum.inr (j, false))
              (by rw [extNodePos_inl, extNodePos_inr_false]; exact h)
            cases heq
      have htgt_ext : dirStep L_all dir p ∈ extPosSet D₀ m seg := by
        rw [← htgt_eq]; cases dir
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr hp_ext))
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr hp_ext))
      have hβ := extBeta_inl seg hD₀ hseg hdisj hav ⟨a.1, haD⟩ ih dir
      dsimp only at hβ
      have hsub : ∀ hpf,
          (⟨if dir then cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) (endptPos (a.1, ih))
            else cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) (endptPos (a.1, ih)), hpf⟩ :
            ↥(extPosSet D₀ m seg)) = ⟨dirStep L_all dir p, htgt_ext⟩ :=
        fun _ ↦ Subtype.ext htgt_eq
      have hβ' : extBeta seg hD₀ hseg hdisj hav (Sum.inl (⟨a.1, haD⟩, ih, dir)) =
          match (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨dirStep L_all dir p, htgt_ext⟩ with
          | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir)
          | Sum.inr b => Sum.inr b :=
        hβ.trans (congrArg (fun q ↦ match (extPosEquiv seg hD₀ hseg hdisj hav).symm q with
          | Sum.inl p' => Sum.inl (p'.1, p'.2, !dir) | Sum.inr b => Sum.inr b) (hsub _))
      have hm := ext_step_match_inl hD₀ hD seg hseg hdisj hav hinside σ (dirStep L_all dir p)
        htgt_ext ((Finset.mem_sort (· ≤ ·)).mp htgt_mem) dir
      rw [h1, hβ']
      rcases hq : eAll.symm ⟨dirStep L_all dir p, (Finset.mem_sort (· ≤ ·)).mp htgt_mem⟩ with
          p' | ⟨j, dj⟩
      · exact hm.1 p' hq
      · have hj : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) = dirStep L_all dir p :=
          (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
        have hdj : dj = !dir := by
          refine seg_step_dj_outside seg hseg p hp_all dir (fun k ↦ ?_) hj
          have h_av : p < (seg k).1 ∨ (seg k).2 < p := by
            have hk := (avoidsSegment_iff a.1 0 (seg k).1 (seg k).2).mp (hav a.1 haD k)
            rw [min_eq_left (hseg k).le, max_eq_right (hseg k).le] at hk
            dsimp only [p]; rw [endptPos_def]
            cases ih
            · exact hk.1 (Subsingleton.elim _ _)
            · exact hk.2 (Subsingleton.elim _ _)
          cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        refine ⟨true, by cases dir <;> simp [hdj], ?_, ?_⟩
        · rw [← hj, hdj]; cases dir <;> simp [segWalkPos, extNodePos_inr_true, extNodePos_inr_false]
        · rw [hm.2 (j, dj) hq]; cases dir <;> simp [hdj, segWalkNode]
  obtain ⟨hw0, hstep1⟩ := hstep1_base
  rcases hq : eAll.symm ⟨dirStep L_all dir p, (Finset.mem_sort (· ≤ ·)).mp htgt_mem⟩ with
      p' | ⟨j, dj⟩
  · rw [hq] at hstep1
    have hp'_pos : endptPos (p'.1.1, p'.2) = dirStep L_all dir p := by
      have h := (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
      dsimp only at h; rw [extNodePos_inl] at h; exact h
    have hkL_eq : k_L = 1 := by
      by_contra hne
      have h1bad := hLbad 1 le_rfl (by omega)
      dsimp only [P_D] at h1bad
      rw [Function.iterate_one, ← hp'_pos,
        decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at h1bad
      cases h1bad
    have hdiag_β : diagramBeta hD (a, ih, dir) = (p'.1, p'.2, !dir) := by
      have hp'_mem : dirStep L_D dir p ∈ componentPositions (Lset ∪ D₀) 0 := by
        cases dir
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
      have hqD : (posEquiv hD).symm ⟨dirStep L_D dir p, hp'_mem⟩ = p' := by
        rw [posEquiv_symm_eq_iff]; dsimp only
        rw [hp'_pos, ← hLhit, hkL_eq, Function.iterate_one]
      cases dir
      · rw [diagramBeta_false]; dsimp only [dirStep, L_D, p] at hqD ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hqD; rw [hqD]; rfl
      · rw [diagramBeta_true]; dsimp only [dirStep, L_D, p] at hqD ⊢
        simp only [↓reduceIte] at hqD; rw [hqD]; rfl
    rw [hdiag_β]
    refine ⟨1, le_rfl, fun _ hj1 hj2 ↦ by omega, hstep1, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq]; exact hw0
  · rw [hq] at hstep1
    obtain ⟨inSeg₀, _, hj_pos, hj_step⟩ := hstep1
    have hkL_gt : 1 < k_L := by
      by_contra hle; have hk1 : k_L = 1 := by omega
      rw [hk1, Function.iterate_one] at hLhit
      have hmem0 : dirStep L_D dir p ∈ componentPositions (Lset ∪ D₀) 0 := by
        cases dir
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
      rw [← hLhit] at hmem0
      have hpos : extNodePos (D₀ := Lset ∪ D₀) seg (Sum.inr (j, dj)) = dirStep L_all dir p :=
        (allPosEquiv_symm_eq_iff seg hD hseg hdisj hav hinside _ _).mp hq
      have heq := allNodePos_injective seg hD hseg hdisj hav hinside
        (a₁ := Sum.inl ((posEquiv hD).symm ⟨_, hmem0⟩)) (a₂ := Sum.inr (j, dj))
        (by rw [extNodePos_inl, endptPos_posEquiv_symm]; exact hpos.symm)
      cases heq
    have hsh : ∀ k, (dirStep L_all dir)^[k + 1] p =
        (dirStep L_all dir)^[k] (segWalkPos seg j inSeg₀ dir) := fun k ↦ by
      rw [Function.iterate_add_apply, Function.iterate_one, hj_pos]
    have hhit_seg : P_D ((dirStep L_all dir)^[k_L - 1] (segWalkPos seg j inSeg₀ dir)) = true := by
      rw [← hsh (k_L - 1), Nat.sub_add_cancel hkL1, hLhit]
      refine decide_eq_true ?_
      cases dir
      · exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (endptPos_mem_componentPositions a ih)))
      · exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (endptPos_mem_componentPositions a ih)))
    obtain ⟨p', hp'1, hp'2, hp'3⟩ := seg_walk_spec hD₀ hL hD seg hseg hdisj hav hinside σ dir
      (k_L - 1) j inSeg₀ (by omega)
      (fun k hk1 hk2 ↦ by rw [← hsh k]; exact hLbad (k + 1) (by omega) (by omega)) hhit_seg
    have hdiag_β : diagramBeta hD (a, ih, dir) = (p'.1, p'.2, !dir) := by
      have hp'_mem : dirStep L_D dir p ∈ componentPositions (Lset ∪ D₀) 0 := by
        cases dir
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
        · exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
      have hqD : (posEquiv hD).symm ⟨dirStep L_D dir p, hp'_mem⟩ = p' := by
        rw [posEquiv_symm_eq_iff]; dsimp only
        rw [hp'1, ← hsh (k_L - 1), Nat.sub_add_cancel hkL1, hLhit]
      cases dir
      · rw [diagramBeta_false]; dsimp only [dirStep, L_D, p] at hqD ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hqD; rw [hqD]; rfl
      · rw [diagramBeta_true]; dsimp only [dirStep, L_D, p] at hqD ⊢
        simp only [↓reduceIte] at hqD; rw [hqD]; rfl
    rw [hdiag_β]
    refine ⟨1 + 2 * (k_L - 1), by omega, fun s hs1 hs2 y heq ↦ ?_, ?_, ?_⟩
    · rw [show s = (s - 1) + 1 by omega, Function.iterate_add_apply, hj_step] at heq
      exact (hp'2 (s - 1) (by omega)).2 y heq
    · rw [add_comm, Function.iterate_add_apply, hj_step, hp'3]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) (fun s hs hs0 ↦ by
        rw [Finset.mem_range] at hs
        rw [show s = (s - 1) + 1 by omega, Function.iterate_add_apply, hj_step]
        exact (hp'2 (s - 1) (by omega)).1)]
      exact hw0

private lemma segWalkNode_reach_locEmb {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) (hD : (Lset ∪ D₀).IsWellFormed) (hLne : Lset.Nonempty)
    {m : ℕ} (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ : ↥(Lset ∪ D₀) → Bool) (i : Fin m) (inSeg dir : Bool) :
    let σ_L : Lset → Bool := fun a ↦ σ ⟨a.1, Finset.mem_union_left D₀ a.2⟩
    let σ₀ : D₀ → Bool := fun b ↦ σ ⟨b.1, Finset.mem_union_right Lset b.2⟩
    let stepU := fun z ↦ locGlueAlpha D₀ Lset m σ_L σ₀
      (locGlueBeta hD₀ hL seg hseg hdisj hav hinside z)
    ∃ n v, stepU^[n] (segWalkNode (D₀ := D₀) (Lset := Lset) i inSeg dir) = locEmb v := by
  classical
  intro σ_L σ₀ stepU
  obtain ⟨b₀, hb₀⟩ := hLne
  let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
  have hnd_all := (extPosSet (Lset ∪ D₀) m seg).sort_nodup (· ≤ ·)
  let P_D : ℕ → Bool := fun x ↦ decide (x ∈ componentPositions (Lset ∪ D₀) 0)
  let x₀ := segWalkPos seg i inSeg dir
  have hx₀_mem : x₀ ∈ L_all := segWalkPos_mem_all seg i inSeg dir
  let p₀ := endptPos (b₀, false)
  have hp₀_D : p₀ ∈ componentPositions (Lset ∪ D₀) 0 :=
    endptPos_mem_componentPositions ⟨b₀, Finset.mem_union_left _ hb₀⟩ false
  have hp₀_mem : p₀ ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr
    (by rw [extPosSet_def]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hp₀_D))
  have hprev_eq : dirStep L_all false = cycPrev L_all := funext fun _ ↦ rfl
  have hnext_eq : dirStep L_all true = cycNext L_all := funext fun _ ↦ rfl
  have hex_t : ∃ t ≥ 1, P_D ((dirStep L_all dir)^[t] x₀) = true := by
    cases dir
    · obtain ⟨K, _, hK⟩ := cycNext_transitive (List.nodup_reverse.mpr hnd_all)
        (List.mem_reverse.mpr hx₀_mem) (List.mem_reverse.mpr hp₀_mem)
      have hprev_mem : ∀ s, (cycPrev L_all)^[s] x₀ ∈ L_all := fun s ↦ by
        induction s with
        | zero => exact hx₀_mem
        | succ _ ih => rw [Function.iterate_succ_apply']; exact cycPrev_mem ih
      have hrev : ∀ s, (cycPrev L_all)^[s] x₀ = (cycNext L_all.reverse)^[s] x₀ := fun s ↦ by
        induction s with
        | zero => rfl
        | succ s ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact cycPrev_eq_cycNext_reverse hnd_all (ih ▸ hprev_mem s)
      by_cases hK0 : K = 0
      · subst hK0; simp only [Function.iterate_zero, id_eq] at hK
        exfalso
        dsimp only [p₀, x₀, segWalkPos] at hK hp₀_D; rw [← hK] at hp₀_D
        have heq := allNodePos_injective seg hD hseg hdisj hav hinside
          (a₁ := Sum.inl ((posEquiv hD).symm ⟨_, hp₀_D⟩))
          (a₂ := Sum.inr (i, !(inSeg == false))) (by
            rw [extNodePos_inl, endptPos_posEquiv_symm]
            cases inSeg <;> simp [extNodePos_inr_false, extNodePos_inr_true])
        cases heq
      · refine ⟨K, Nat.pos_of_ne_zero hK0, ?_⟩
        rw [hprev_eq, hrev K, hK]; exact decide_eq_true hp₀_D
    · obtain ⟨K, _, hK⟩ := cycNext_transitive hnd_all hx₀_mem hp₀_mem
      by_cases hK0 : K = 0
      · subst hK0; simp only [Function.iterate_zero, id_eq] at hK
        exfalso
        dsimp only [p₀, x₀, segWalkPos] at hK hp₀_D; rw [← hK] at hp₀_D
        have heq := allNodePos_injective seg hD hseg hdisj hav hinside
          (a₁ := Sum.inl ((posEquiv hD).symm ⟨_, hp₀_D⟩))
          (a₂ := Sum.inr (i, !(inSeg == true))) (by
            rw [extNodePos_inl, endptPos_posEquiv_symm]
            cases inSeg <;> simp [extNodePos_inr_false, extNodePos_inr_true])
        cases heq
      · refine ⟨K, Nat.pos_of_ne_zero hK0, ?_⟩
        rw [hnext_eq, hK]; exact decide_eq_true hp₀_D
  let t_min := Nat.find hex_t
  have ht_spec := Nat.find_spec hex_t
  have ht_min : ∀ k, 1 ≤ k → k < t_min → P_D ((dirStep L_all dir)^[k] x₀) = false := by
    intro k hk1 hk2
    have hno := Nat.find_min hex_t hk2; push Not at hno
    cases hP : P_D ((dirStep L_all dir)^[k] x₀)
    · rfl
    · exact (hno hk1 hP).elim
  obtain ⟨p', _, _, hp'3⟩ := seg_walk_spec hD₀ hL hD seg hseg hdisj hav hinside σ dir t_min i
    inSeg ht_spec.1 ht_min ht_spec.2
  exact ⟨2 * t_min, diagramAlpha (Lset ∪ D₀) σ (p'.1, p'.2, !dir), hp'3⟩

/-- General finite-boundary gluing factorization for `Lset ∪ D₀`: every crossing of `Lset` lies
strictly inside one of `m` pairwise disjoint segments `seg` avoided by `D₀`, and `Lset` is
nonempty. -/
theorem diagram_segment_factor {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) (hD : (Lset ∪ D₀).IsWellFormed) (hLne : Lset.Nonempty)
    {m : ℕ} [NeZero m] (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ : ↥(Lset ∪ D₀) → Bool) :
    let σ_L : Lset → Bool := fun a ↦ σ ⟨a.1, Finset.mem_union_left D₀ a.2⟩
    let σ₀ : D₀ → Bool := fun b ↦ σ ⟨b.1, Finset.mem_union_right Lset b.2⟩
    loopTerm (diagramAlpha (Lset ∪ D₀) σ) (diagramBeta hD) (diagramWeight (Lset ∪ D₀) σ) =
      closedPart (localAlpha Lset m σ_L) (locBeta seg hL hseg hdisj hinside)
        (localWeight Lset m σ_L) *
      closedPart (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav) (extWeight D₀ m σ₀) *
      loopTerm (Equiv.sumCongr
        (retBdry (localAlpha Lset m σ_L) (locBeta seg hL hseg hdisj hinside)
          (localAlpha_involutive Lset m σ_L) (locBeta_involutive seg hL hseg hdisj hinside))
        (retBdry (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
          (extAlpha_involutive D₀ m σ₀) (extBeta_involutive seg hD₀ hseg hdisj hav)))
        (Equiv.sumComm (Fin m × Bool) (Fin m × Bool))
        (Sum.elim (bdryWeight (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
          (extWeight D₀ m σ₀))
          (bdryWeight (localAlpha Lset m σ_L) (locBeta seg hL hseg hdisj hinside)
            (localWeight Lset m σ_L))) := by
  classical
  intro σ_L σ₀
  have hdisj_LD := disjoint_of_inside_avoids seg hseg hav hinside
  let α₁ := localAlpha Lset m σ_L
  let β₁ := locBeta seg hL hseg hdisj hinside
  let α₂ := extAlpha D₀ m σ₀
  let β₂ := extBeta seg hD₀ hseg hdisj hav
  have hα₁ := localAlpha_involutive Lset m σ_L
  have hβ₁ := locBeta_involutive seg hL hseg hdisj hinside
  have hα₂ := extAlpha_involutive D₀ m σ₀
  have hβ₂ := extBeta_involutive seg hD₀ hseg hdisj hav
  let αU := locGlueAlpha D₀ Lset m σ_L σ₀
  let βU := locGlueBeta hD₀ hL seg hseg hdisj hav hinside
  let wU := locGlueWeight D₀ Lset m σ_L σ₀
  have hαU : ∀ u, αU (αU u) = u := by
    rintro (z | z)
    · exact congrArg Sum.inl (hα₁ z)
    · exact congrArg Sum.inr (hα₂ z)
  have hβU : ∀ u, βU (βU u) = u := by
    rintro ((v | b) | (v | b))
    · simp only [βU, glueBeta_inl_inl]; exact congrArg (Sum.inl ∘ Sum.inl) (hβ₁ v)
    · simp [βU]
    · simp only [βU, glueBeta_inr_inl]; exact congrArg (Sum.inr ∘ Sum.inl) (hβ₂ v)
    · simp [βU]
  have hα_conj : ∀ v, αU (locEmb v) = locEmb (diagramAlpha (Lset ∪ D₀) σ v) := fun v ↦ by
    by_cases hv : v.1.1 ∈ Lset
    · have hda : (diagramAlpha (Lset ∪ D₀) σ v).1.1 ∈ Lset := by rw [diagramAlpha_apply]; exact hv
      rw [locEmb_mem_L (D₀ := D₀) (m := m) (v := v) hv,
        locEmb_mem_L (D₀ := D₀) (m := m) hda]
      simp only [αU, Equiv.sumCongr_apply, Sum.map_inl, localAlpha_inl_inl, diagramAlpha_apply]
      rfl
    · have hvD : v.1.1 ∈ D₀ := (Finset.mem_union.mp v.1.2).resolve_left hv
      have hda : (diagramAlpha (Lset ∪ D₀) σ v).1.1 ∈ D₀ := by rw [diagramAlpha_apply]; exact hvD
      rw [locEmb_mem_D (D₀ := D₀) (Lset := Lset) (m := m) (v := v) hdisj_LD hvD,
        locEmb_mem_D (D₀ := D₀) (Lset := Lset) (m := m) hdisj_LD hda]
      simp only [αU, Equiv.sumCongr_apply, Sum.map_inr, extAlpha_inl_inl, diagramAlpha_apply]
      rfl
  have hV_spec := local_step_V_spec hD₀ hL hD seg hseg hdisj hav hinside σ
  let kFun : ↥(Lset ∪ D₀) × Bool × Bool → ℕ := fun v ↦ Classical.choose (hV_spec v)
  have hk_spec := fun v ↦ Classical.choose_spec (hV_spec v)
  let stepU := fun z ↦ αU (βU z)
  have hseg_reach := fun i inSeg dir ↦
    segWalkNode_reach_locEmb hD₀ hL hD hLne seg hseg hdisj hav hinside σ i inSeg dir
  have htouch : ∀ u, ∃ n v, stepU^[n] u = locEmb v := by
    rintro (((⟨a, ih, d⟩ | ⟨i, d⟩) | ⟨i, d⟩) | ((⟨b, ih, d⟩ | ⟨i, d⟩) | ⟨i, d⟩))
    · refine ⟨0, (⟨a.1, Finset.mem_union_left _ a.2⟩, ih, d), ?_⟩
      rw [Function.iterate_zero, id_eq, locEmb_mem_L (D₀ := D₀) (m := m) a.2]
    · have h1 : stepU (Sum.inl (Sum.inl (Sum.inr (i, d)))) =
          Sum.inl (localAlpha Lset m σ_L (Sum.inl (locBeta seg hL hseg hdisj hinside
            (Sum.inr (i, d))))) :=
        locGlue_step_inl_inl hD₀ hL seg hseg hdisj hav hinside σ_L σ₀ (Sum.inr (i, d))
      let tgt := if d then cycPrev ((locPosSet Lset m seg).sort (· ≤ ·)) (seg i).2
        else cycNext ((locPosSet Lset m seg).sort (· ≤ ·)) (seg i).1
      have hp_loc : locNodePos (Lset := Lset) seg (Sum.inr (i, d)) ∈
          (locPosSet Lset m seg).sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem (Lset := Lset) seg (Sum.inr (i, d)))
      have htgt_loc : tgt ∈ locPosSet Lset m seg := by
        cases d
        · rw [locNodePos_inr_false] at hp_loc
          exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem hp_loc)
        · rw [locNodePos_inr_true] at hp_loc
          exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem hp_loc)
      have hβ := locBeta_inr seg hL hseg hdisj hinside i d
      dsimp only at hβ
      have hsub : ∀ hpf, (⟨tgt, hpf⟩ : ↥(locPosSet Lset m seg)) = ⟨tgt, htgt_loc⟩ := fun _ ↦ rfl
      rw [hsub _] at hβ
      rw [hβ] at h1
      rcases hq : (locPosEquiv seg hL hseg hdisj hinside).symm ⟨tgt, htgt_loc⟩ with
          p' | ⟨j, dj⟩
      · have hq' : (locPosEquiv seg hL hseg hdisj hinside).symm ⟨tgt, htgt_loc⟩ = Sum.inl p' := hq
        change stepU (Sum.inl (Sum.inl (Sum.inr (i, d)))) = _ at h1
        rw [hq'] at h1; dsimp only at h1; rw [localAlpha_inl_inl] at h1
        refine ⟨1, diagramAlpha (Lset ∪ D₀) σ
          (⟨p'.1.1, Finset.mem_union_left _ p'.1.2⟩, p'.2, d), ?_⟩
        rw [Function.iterate_one, h1, diagramAlpha_apply, diagramAlpha_apply]
        rw [locEmb_mem_L (D₀ := D₀) (m := m) (v := (_, _, _)) p'.1.2]
      · have hq' : (locPosEquiv seg hL hseg hdisj hinside).symm ⟨tgt, htgt_loc⟩ =
            Sum.inr (j, dj) := hq
        change stepU (Sum.inl (Sum.inl (Sum.inr (i, d)))) = _ at h1
        rw [hq'] at h1; dsimp only at h1; rw [localAlpha_inl_inr] at h1
        obtain ⟨n, v, hn⟩ := hseg_reach j false dj
        refine ⟨n + 1, v, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_one, h1]
        convert hn using 2
        simp [segWalkNode]
    · obtain ⟨n, v, hv⟩ := hseg_reach i false d
      refine ⟨n, v, ?_⟩
      convert hv using 2
      simp [segWalkNode]
    · refine ⟨0, (⟨b.1, Finset.mem_union_right _ b.2⟩, ih, d), ?_⟩
      rw [Function.iterate_zero, id_eq, locEmb_mem_D (D₀ := D₀) (Lset := Lset) (m := m)
        hdisj_LD b.2]
    · have h1 : stepU (Sum.inr (Sum.inl (Sum.inr (i, d)))) =
          Sum.inr (extAlpha D₀ m σ₀ (Sum.inl (extBeta seg hD₀ hseg hdisj hav
            (Sum.inr (i, d))))) :=
        locGlue_step_inr_inl hD₀ hL seg hseg hdisj hav hinside σ_L σ₀ (Sum.inr (i, d))
      let tgt := if d then cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) (seg i).2
        else cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) (seg i).1
      have hp_ext : extNodePos (D₀ := D₀) seg (Sum.inr (i, d)) ∈
          (extPosSet D₀ m seg).sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem (D₀ := D₀) seg (Sum.inr (i, d)))
      have htgt_ext : tgt ∈ extPosSet D₀ m seg := by
        cases d
        · rw [extNodePos_inr_false] at hp_ext
          exact (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem hp_ext)
        · rw [extNodePos_inr_true] at hp_ext
          exact (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem hp_ext)
      have hβ := extBeta_inr seg hD₀ hseg hdisj hav i d
      dsimp only at hβ
      have hsub : ∀ hpf, (⟨tgt, hpf⟩ : ↥(extPosSet D₀ m seg)) = ⟨tgt, htgt_ext⟩ := fun _ ↦ rfl
      rw [hsub _] at hβ
      rw [hβ] at h1
      rcases hq : (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, htgt_ext⟩ with
          p' | ⟨j, dj⟩
      · have hq' : (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, htgt_ext⟩ = Sum.inl p' := hq
        change stepU (Sum.inr (Sum.inl (Sum.inr (i, d)))) = _ at h1
        rw [hq'] at h1; dsimp only at h1; rw [extAlpha_inl_inl] at h1
        refine ⟨1, diagramAlpha (Lset ∪ D₀) σ
          (⟨p'.1.1, Finset.mem_union_right _ p'.1.2⟩, p'.2, !d), ?_⟩
        rw [Function.iterate_one, h1, diagramAlpha_apply, diagramAlpha_apply]
        rw [locEmb_mem_D (D₀ := D₀) (Lset := Lset) (m := m) (v := (_, _, _)) hdisj_LD p'.1.2]
      · have hq' : (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, htgt_ext⟩ =
            Sum.inr (j, dj) := hq
        change stepU (Sum.inr (Sum.inl (Sum.inr (i, d)))) = _ at h1
        rw [hq'] at h1; dsimp only at h1; rw [extAlpha_inl_inr] at h1
        obtain ⟨n, v, hn⟩ := hseg_reach j true (!dj)
        refine ⟨n + 1, v, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_one, h1]
        convert hn using 2
        simp [segWalkNode]
    · obtain ⟨n, v, hv⟩ := hseg_reach i true (!d)
      refine ⟨n, v, ?_⟩
      convert hv using 2
      simp [segWalkNode]
  have hquot : loopTerm αU βU wU =
      loopTerm (diagramAlpha (Lset ∪ D₀) σ) (diagramBeta hD) (diagramWeight (Lset ∪ D₀) σ) :=
    loopTerm_of_segment_quotient hαU hβU (fun v ↦ diagramAlpha_involutive (Lset ∪ D₀) σ v)
      (fun v ↦ diagramBeta_involutive hD v) locEmb locEmb_injective hα_conj kFun
      (fun v ↦ (hk_spec v).1) (fun v j hj1 hj2 y ↦ (hk_spec v).2.1 j hj1 hj2 y)
      (fun v ↦ (hk_spec v).2.2.1) (fun v ↦ (hk_spec v).2.2.2) htouch
  have hglue := loopTerm_glue (B := Fin m × Bool) hα₁ hβ₁ hα₂ hβ₂
    (w₁ := localWeight Lset m σ_L) (w₂ := extWeight D₀ m σ₀)
  rw [← hquot]
  convert hglue

/-- Factorization of `arrowStateTerm` for `Lset ∪ D₀` across `m` pairwise disjoint segments. -/
theorem arrowStateTerm_segment_factor {D₀ Lset : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    (hL : Lset.IsWellFormed) (hD : (Lset ∪ D₀).IsWellFormed) (hLne : Lset.Nonempty)
    {m : ℕ} [NeZero m] (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (σ_L : Lset → Bool) (σ₀ : D₀ → Bool) :
    let σ : ↥(Lset ∪ D₀) → Bool := fun x ↦
      if hx : x.1 ∈ Lset then σ_L ⟨x.1, hx⟩
      else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
    arrowStateTerm hD σ =
      MvPolynomial.C (∏ a : Lset, if σ_L a then arrowA else arrowAInv) *
      closedPart (localAlpha Lset m σ_L) (locBeta seg hL hseg hdisj hinside)
        (localWeight Lset m σ_L) *
      MvPolynomial.C (∏ b : D₀, if σ₀ b then arrowA else arrowAInv) *
      closedPart (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav) (extWeight D₀ m σ₀) *
      loopTerm (Equiv.sumCongr
        (retBdry (localAlpha Lset m σ_L) (locBeta seg hL hseg hdisj hinside)
          (localAlpha_involutive Lset m σ_L) (locBeta_involutive seg hL hseg hdisj hinside))
        (retBdry (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
          (extAlpha_involutive D₀ m σ₀) (extBeta_involutive seg hD₀ hseg hdisj hav)))
        (Equiv.sumComm (Fin m × Bool) (Fin m × Bool))
        (Sum.elim (bdryWeight (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
          (extWeight D₀ m σ₀))
          (bdryWeight (localAlpha Lset m σ_L) (locBeta seg hL hseg hdisj hinside)
            (localWeight Lset m σ_L))) := by
  classical
  intro σ
  have hdisj_LD := disjoint_of_inside_avoids seg hseg hav hinside
  have hσ_L : (fun a : Lset ↦ σ ⟨a.1, Finset.mem_union_left D₀ a.2⟩) = σ_L := by
    funext a; simp only [σ, a.2, ↓reduceDIte]
  have hσ₀ : (fun b : D₀ ↦ σ ⟨b.1, Finset.mem_union_right Lset b.2⟩) = σ₀ := by
    funext b; simp only [σ, Finset.disjoint_right.mp hdisj_LD b.2, ↓reduceDIte]
  have hσ_eq : (fun x : ↥(Lset ∪ D₀) ↦ if σ x then arrowA else arrowAInv) = fun x ↦
      if hx : x.1 ∈ Lset then (if σ_L ⟨x.1, hx⟩ then arrowA else arrowAInv)
      else (if hx' : x.1 ∈ D₀ then (if σ₀ ⟨x.1, hx'⟩ then arrowA else arrowAInv) else 1) := by
    funext x
    by_cases hxL : x.1 ∈ Lset
    · simp only [σ, hxL, ↓reduceDIte]
    · have hxD : x.1 ∈ D₀ := (Finset.mem_union.mp x.2).resolve_left hxL
      simp only [σ, hxL, ↓reduceDIte, hxD]
  have hprod : (∏ x : ↥(Lset ∪ D₀), if σ x then arrowA else arrowAInv) =
      (∏ a : Lset, if σ_L a then arrowA else arrowAInv) *
      (∏ b : D₀, if σ₀ b then arrowA else arrowAInv) := by
    rw [hσ_eq, Finset.prod_coe_sort (Lset ∪ D₀) (fun x ↦
        if hx : x ∈ Lset then (if σ_L ⟨x, hx⟩ then arrowA else arrowAInv)
        else (if hx' : x ∈ D₀ then (if σ₀ ⟨x, hx'⟩ then arrowA else arrowAInv) else 1)),
      Finset.prod_union hdisj_LD]
    congr 1
    · rw [← Finset.prod_coe_sort Lset (fun x ↦
        if hx : x ∈ Lset then (if σ_L ⟨x, hx⟩ then arrowA else arrowAInv)
        else (if hx' : x ∈ D₀ then (if σ₀ ⟨x, hx'⟩ then arrowA else arrowAInv) else 1))]
      refine Finset.prod_congr rfl fun x _ ↦ ?_; simp only [x.2, ↓reduceDIte]
    · rw [← Finset.prod_coe_sort D₀ (fun x ↦
        if hx : x ∈ Lset then (if σ_L ⟨x, hx⟩ then arrowA else arrowAInv)
        else (if hx' : x ∈ D₀ then (if σ₀ ⟨x, hx'⟩ then arrowA else arrowAInv) else 1))]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp only [Finset.disjoint_right.mp hdisj_LD x.2, ↓reduceDIte, x.2]
  have hfac := diagram_segment_factor hD₀ hL hD hLne seg hseg hdisj hav hinside σ
  rw [hσ_L, hσ₀] at hfac
  rw [arrowStateTerm_def, hprod, map_mul, hfac]
  ring

end LocalSegmentGlue

end PaperLib.KnotTheory.Virtual
