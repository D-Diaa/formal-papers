/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowCyclicList

import Mathlib.Tactic.IntervalCases

/-!
# Exterior Segment Decomposition for Gauss Diagrams

This module establishes the finite-boundary gluing factorization `loopTerm_empty_glue_ext`,
factoring an ambient `1`-component Gauss diagram `D₀` avoiding `m` pairwise disjoint directed
segments `seg` through the empty local tangle `(emptyTangleAlpha m, 1, 0)` glued to
`(extAlpha, extBeta, extWeight)`. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.KnotTheory.Virtual.mem_extSort_inl`,
  `PaperLib.KnotTheory.Virtual.mem_extSort_seg_lo`,
  `PaperLib.KnotTheory.Virtual.mem_extSort_seg_hi`,
  `PaperLib.KnotTheory.Virtual.seg_endpoint_notMem_compPos`,
  `PaperLib.KnotTheory.Virtual.ext_next_ne_hi`,
  `PaperLib.KnotTheory.Virtual.ext_prev_ne_lo`: membership, avoidance separation, and cyclic
  neighbor exclusions on the sorted exterior position list.
* `PaperLib.KnotTheory.Virtual.compSet_alpha`,
  `PaperLib.KnotTheory.Virtual.compSet_closed_alpha`,
  `PaperLib.KnotTheory.Virtual.step_reach_symm`: invariance and orbit symmetry for bipartite
  involutions.
* `PaperLib.KnotTheory.Virtual.loopTerm_empty_glue_ext`: exterior gluing factorization against the
  empty local tangle.

## References

* L. H. Kauffman, *Virtual knot theory* (1999), European Journal of Combinatorics 20, 663--690,
  doi:10.1006/eujc.1999.0314.
* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Ch. 1, 3, ISBN 978-0-387-98254-0.

## Tags

virtual knot, Gauss diagram, tangle decomposition, arrow polynomial, segment gluing
-/

public section

open KnotTheory KnotTheory.Virtual

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 1: Sorted Exterior Position Membership and Walk Helpers -/

section EmptyTangleGlue

/-- Every crossing half-endpoint of `D₀` lies in the sorted exterior position list. -/
lemma mem_extSort_inl (D₀ : GaussDiagram 1) {m : ℕ} (seg : Fin m → ℕ × ℕ) (p : ↥D₀ × Bool) :
    endptPos (p.1.1, p.2) ∈ (extPosSet D₀ m seg).sort (· ≤ ·) := by
  rw [← extNodePos_inl (D₀ := D₀) seg p]
  exact (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem (D₀ := D₀) seg (Sum.inl p))

/-- The inlet position `(seg i).1` of segment `i` lies in the sorted exterior position list. -/
lemma mem_extSort_seg_lo (D₀ : GaussDiagram 1) {m : ℕ} (seg : Fin m → ℕ × ℕ) (i : Fin m) :
    (seg i).1 ∈ (extPosSet D₀ m seg).sort (· ≤ ·) := by
  rw [← extNodePos_inr_false (D₀ := D₀) seg i]
  exact (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem (D₀ := D₀) seg (Sum.inr (i, false)))

/-- The outlet position `(seg i).2` of segment `i` lies in the sorted exterior position list. -/
lemma mem_extSort_seg_hi (D₀ : GaussDiagram 1) {m : ℕ} (seg : Fin m → ℕ × ℕ) (i : Fin m) :
    (seg i).2 ∈ (extPosSet D₀ m seg).sort (· ≤ ·) := by
  rw [← extNodePos_inr_true (D₀ := D₀) seg i]
  exact (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem (D₀ := D₀) seg (Sum.inr (i, true)))

/-- Applying the involution `α` preserves the connected component `compSet α β v`. -/
lemma compSet_alpha {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) (v : V) :
    compSet α β (α v) = compSet α β v := by
  refine compSet_eq_of_mem hα hβ ?_
  rw [mem_compSet_iff hα hβ]
  right
  rw [mem_permOrbit_iff]
  refine ⟨1, ?_⟩
  rw [pow_one, Equiv.Perm.mul_apply, hβ]

/-- Connected components `compSet α β v` are closed under `α`. -/
lemma compSet_closed_alpha {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) {u v : V}
    (h : u ∈ compSet α β v) : α u ∈ compSet α β v := by
  rw [← compSet_eq_of_mem hα hβ h, ← compSet_alpha hα hβ u]
  exact mem_compSet_self α β (α u)

/-- Forward reachability under `fun z ↦ αU (βU z)` on a finite set is symmetric. -/
lemma step_reach_symm {U : Type*} [Finite U]
    (αU βU : Equiv.Perm U) {x u : U} (h : ∃ n, (fun z ↦ αU (βU z))^[n] x = u) :
    ∃ m, (fun z ↦ αU (βU z))^[m] u = x := by
  let _ := Fintype.ofFinite U
  classical
  have hit : ∀ (k : ℕ) (z : U), (fun y ↦ αU (βU y))^[k] z = ((αU * βU) ^ k) z := fun k ↦ by
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  rcases h with ⟨n, hn⟩
  have hmem : u ∈ permOrbit (αU * βU) x := by
    rw [mem_permOrbit_iff]; exact ⟨n, (hit n x).symm.trans hn⟩
  have hmem' : x ∈ permOrbit (αU * βU) u := by
    rw [permOrbit_eq_of_mem hmem]; exact mem_permOrbit_self _ _
  rcases mem_permOrbit_iff.mp hmem' with ⟨m, hm⟩
  exact ⟨m, (hit m u).trans hm⟩

private lemma cycNext_pow_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) (s : ℕ) :
    (cycNext L)^[s] x ∈ L := by
  induction s with
  | zero => exact hx
  | succ s ih => rw [Function.iterate_succ_apply']; exact cycNext_mem ih

private lemma cycPrev_pow_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) (s : ℕ) :
    (cycPrev L)^[s] x ∈ L := by
  induction s with
  | zero => exact hx
  | succ s ih => rw [Function.iterate_succ_apply']; exact cycPrev_mem ih

private lemma cycNext_pow_cycPrev_pow {L : List ℕ} (hL : L.Nodup) {x : ℕ} (hx : x ∈ L) (s : ℕ) :
    (cycNext L)^[s] ((cycPrev L)^[s] x) = x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply' (cycPrev L), Function.iterate_succ_apply (cycNext L),
      cycNext_cycPrev hL (cycPrev_pow_mem hx s), ih]

private lemma cycPrev_pow_cycNext_pow {L : List ℕ} (hL : L.Nodup) {x : ℕ} (hx : x ∈ L) (s : ℕ) :
    (cycPrev L)^[s] ((cycNext L)^[s] x) = x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply' (cycNext L), Function.iterate_succ_apply (cycPrev L),
      cycPrev_cycNext hL (cycNext_pow_mem hx s), ih]

/-- No segment endpoint lies in the ambient component position set `componentPositions D₀ 0`. -/
lemma seg_endpoint_notMem_compPos {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (i : Fin m) (d : Bool) :
    extNodePos (D₀ := D₀) seg (Sum.inr (i, d)) ∉ componentPositions D₀ 0 := by
  intro hmem
  exact absurd (extNodePos_injective seg hD₀ hseg hdisj hav
    (a₁ := Sum.inl ((posEquiv hD₀).symm ⟨_, hmem⟩)) (a₂ := Sum.inr (i, d)) (by
      rw [extNodePos_inl]
      exact (endptPos_posEquiv_symm hD₀ ⟨_, hmem⟩).trans rfl)) (by simp)

private lemma seg_hi_ne_lo {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (i j : Fin m) : (seg i).2 ≠ (seg j).1 := fun h ↦
  absurd (extNodePos_injective seg hD₀ hseg hdisj hav
    (a₁ := Sum.inr (i, true)) (a₂ := Sum.inr (j, false)) (by
      rw [extNodePos_inr_true, extNodePos_inr_false]; exact h)) (by simp)

private lemma inl_ne_seg {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (p : ↥D₀ × Bool) (j : Fin m) (d : Bool) :
    endptPos (p.1.1, p.2) ≠ extNodePos (D₀ := D₀) seg (Sum.inr (j, d)) := fun h ↦
  absurd (extNodePos_injective seg hD₀ hseg hdisj hav
    (a₁ := Sum.inl p) (a₂ := Sum.inr (j, d)) (by rw [extNodePos_inl]; exact h)) (by simp)

/-- Along the sorted exterior position list, the cyclic successor of `x ≠ (seg j).1` cannot equal
the outlet `(seg j).2`. -/
lemma ext_next_ne_hi {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (x : ℕ) (hx : x ∈ (extPosSet D₀ m seg).sort (· ≤ ·)) (j : Fin m) (hx_ne : x ≠ (seg j).1) :
    cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) x ≠ (seg j).2 := by
  intro heq
  let L := (extPosSet D₀ m seg).sort (· ≤ ·)
  have hsort := (extPosSet D₀ m seg).pairwise_sort (· ≤ ·)
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have ha : (seg j).1 ∈ L := mem_extSort_seg_lo D₀ seg j
  have hb : (seg j).2 ∈ L := mem_extSort_seg_hi D₀ seg j
  have hprev := cycPrev_eq_of_no_between hsort hnd ha hb (hseg j)
    (ext_no_between seg hseg hdisj hav j)
  rw [← heq, cycPrev_cycNext hnd hx] at hprev
  exact hx_ne hprev

/-- Along the sorted exterior position list, the cyclic predecessor of `x ≠ (seg j).2` cannot
equal the inlet `(seg j).1`. -/
lemma ext_prev_ne_lo {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (x : ℕ) (hx : x ∈ (extPosSet D₀ m seg).sort (· ≤ ·)) (j : Fin m) (hx_ne : x ≠ (seg j).2) :
    cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) x ≠ (seg j).1 := by
  intro heq
  let L := (extPosSet D₀ m seg).sort (· ≤ ·)
  have hsort := (extPosSet D₀ m seg).pairwise_sort (· ≤ ·)
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have ha : (seg j).1 ∈ L := mem_extSort_seg_lo D₀ seg j
  have hb : (seg j).2 ∈ L := mem_extSort_seg_hi D₀ seg j
  have hnext := cycNext_eq_of_no_between hsort hnd ha hb (hseg j)
    (ext_no_between seg hseg hdisj hav j)
  rw [← heq, cycNext_cycPrev hnd hx] at hnext
  exact hx_ne hnext

private abbrev EmptyGlueVert (D₀ : GaussDiagram 1) (m : ℕ) : Type :=
  (Empty ⊕ (Fin m × Bool)) ⊕ ((↥D₀ × Bool × Bool ⊕ Fin m × Bool) ⊕ (Fin m × Bool))

private abbrev emptyGlueAlpha (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) :
    Equiv.Perm (EmptyGlueVert D₀ m) :=
  Equiv.sumCongr (emptyTangleAlpha m) (extAlpha D₀ m σ₀)

private noncomputable abbrev emptyGlueBeta (D₀ : GaussDiagram 1) (hD₀ : D₀.IsWellFormed) {m : ℕ}
    (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2) :
    Equiv.Perm (EmptyGlueVert D₀ m) :=
  glueBeta (B := Fin m × Bool) (1 : Equiv.Perm Empty) (extBeta seg hD₀ hseg hdisj hav)

private abbrev emptyGlueWeight (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) :
    EmptyGlueVert D₀ m → ℤ :=
  Sum.elim (Sum.elim 0 0) (Sum.elim (extWeight D₀ m σ₀) 0)

private abbrev emptyGlueEmb {D₀ : GaussDiagram 1} {m : ℕ}
    (v : ↥D₀ × Bool × Bool) : EmptyGlueVert D₀ m :=
  Sum.inr (Sum.inl (Sum.inl v))

private lemma emptyGlue_step_inl_inr (D₀ : GaussDiagram 1) (hD₀ : D₀.IsWellFormed) {m : ℕ}
    (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) (i : Fin m) (d : Bool) :
    emptyGlueAlpha D₀ m σ₀
      (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav (Sum.inl (Sum.inr (i, d)))) =
      Sum.inr (Sum.inl (Sum.inr (i, d))) := by
  simp [glueBeta_inl_inr, Equiv.sumCongr_apply, extAlpha_inr]

private lemma emptyGlue_step_inr_inr (D₀ : GaussDiagram 1) (hD₀ : D₀.IsWellFormed) {m : ℕ}
    (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) (i : Fin m) (d : Bool) :
    emptyGlueAlpha D₀ m σ₀
      (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav (Sum.inr (Sum.inr (i, d)))) =
      Sum.inl (Sum.inr (i, !d)) := by
  simp [glueBeta_inr_inr, Equiv.sumCongr_apply, emptyTangleAlpha_inr]

private lemma emptyGlue_step_inr_inl (D₀ : GaussDiagram 1) (hD₀ : D₀.IsWellFormed) {m : ℕ}
    (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) (v : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) :
    emptyGlueAlpha D₀ m σ₀
      (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav (Sum.inr (Sum.inl v))) =
      Sum.inr (extAlpha D₀ m σ₀ (Sum.inl (extBeta seg hD₀ hseg hdisj hav v))) := by
  simp [glueBeta_inr_inl, Equiv.sumCongr_apply]

private lemma emptyGlue_step_seg2 (D₀ : GaussDiagram 1) (hD₀ : D₀.IsWellFormed) {m : ℕ}
    (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) (i : Fin m) (d : Bool) :
    (fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[2]
      (Sum.inr (Sum.inr (i, d))) = Sum.inr (Sum.inl (Sum.inr (i, !d))) := by
  rw [show (2 : ℕ) = 1 + 1 by omega, Function.iterate_add_apply, Function.iterate_one,
    emptyGlue_step_inr_inr, emptyGlue_step_inl_inr]

private lemma emptyGlue_step_seg3 (D₀ : GaussDiagram 1) (hD₀ : D₀.IsWellFormed) {m : ℕ}
    (seg : Fin m → ℕ × ℕ) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) (i : Fin m) (d : Bool) :
    (fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[3]
      (Sum.inr (Sum.inr (i, d))) =
      Sum.inr (extAlpha D₀ m σ₀ (Sum.inl (extBeta seg hD₀ hseg hdisj hav (Sum.inr (i, !d))))) := by
  rw [show (3 : ℕ) = 1 + 2 by omega, Function.iterate_add_apply, emptyGlue_step_seg2,
    Function.iterate_one, emptyGlue_step_inr_inl]

private lemma ext_next_hi_inr {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    {x : ℕ} (hx : x ∈ (extPosSet D₀ m seg).sort (· ≤ ·))
    (hx_ne : ∀ j : Fin m, x ≠ (seg j).1) {j₀ : Fin m} {dj₀ : Bool}
    (hq : (extPosEquiv seg hD₀ hseg hdisj hav).symm
      ⟨cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) x,
        (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem hx)⟩ = Sum.inr (j₀, dj₀)) :
    dj₀ = false ∧ cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) x = (seg j₀).1 := by
  have hdj : dj₀ = false := by
    cases dj₀
    · rfl
    · exfalso
      have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
      dsimp only at hval; rw [extNodePos_inr_true] at hval
      exact ext_next_ne_hi seg hseg hdisj hav x hx j₀ (hx_ne j₀) hval.symm
  subst hdj
  have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
  dsimp only at hval; rw [extNodePos_inr_false] at hval
  exact ⟨rfl, hval.symm⟩

private lemma ext_prev_lo_inr {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    {x : ℕ} (hx : x ∈ (extPosSet D₀ m seg).sort (· ≤ ·))
    (hx_ne : ∀ j : Fin m, x ≠ (seg j).2) {j₀ : Fin m} {dj₀ : Bool}
    (hq : (extPosEquiv seg hD₀ hseg hdisj hav).symm
      ⟨cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) x,
        (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem hx)⟩ = Sum.inr (j₀, dj₀)) :
    dj₀ = true ∧ cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) x = (seg j₀).2 := by
  have hdj : dj₀ = true := by
    cases dj₀
    · exfalso
      have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
      dsimp only at hval; rw [extNodePos_inr_false] at hval
      exact ext_prev_ne_lo seg hseg hdisj hav x hx j₀ (hx_ne j₀) hval.symm
    · rfl
  subst hdj
  have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
  dsimp only at hval; rw [extNodePos_inr_true] at hval
  exact ⟨rfl, hval.symm⟩

private lemma loopTerm_empty_glue_ext_empty {m : ℕ} [NeZero m] (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (σ₀ : (∅ : GaussDiagram 1) → Bool) :
    let hD₀ : (∅ : GaussDiagram 1).IsWellFormed := GaussDiagram.isWellFormed_empty
    let hav : ∀ b ∈ (∅ : GaussDiagram 1), ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2 :=
      fun _ h ↦ (Finset.notMem_empty _ h).elim
    loopTerm (diagramAlpha ∅ σ₀) (diagramBeta hD₀) (diagramWeight ∅ σ₀) =
      closedPart (extAlpha ∅ m σ₀) (extBeta seg hD₀ hseg hdisj hav) (extWeight ∅ m σ₀) *
        loopTerm (Equiv.sumCongr (retBdry (emptyTangleAlpha m) 1 (emptyTangleAlpha_involutive m)
          (fun e ↦ e.elim)) (retBdry (extAlpha ∅ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
          (extAlpha_involutive ∅ m σ₀) (extBeta_involutive seg hD₀ hseg hdisj hav)))
          (Equiv.sumComm (Fin m × Bool) (Fin m × Bool))
          (Sum.elim (bdryWeight (extAlpha ∅ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
            (extWeight ∅ m σ₀)) (bdryWeight (emptyTangleAlpha m) 1 0)) := by
  classical
  intro hD₀ hav
  let α₁ := emptyTangleAlpha m
  let β₁ : Equiv.Perm Empty := 1
  let α₂ := extAlpha ∅ m σ₀
  let β₂ := extBeta seg hD₀ hseg hdisj hav
  have hα₁ := emptyTangleAlpha_involutive m
  have hβ₁ : ∀ e : Empty, β₁ (β₁ e) = e := fun e ↦ e.elim
  have hα₂ := extAlpha_involutive ∅ m σ₀
  have hβ₂ := extBeta_involutive seg hD₀ hseg hdisj hav
  let αU := emptyGlueAlpha ∅ m σ₀
  let βU := emptyGlueBeta ∅ hD₀ seg hseg hdisj hav
  let wU := emptyGlueWeight ∅ m σ₀
  have hwU : ∀ u, wU u = 0 := by
    rintro ((⟨e⟩ | b) | ((⟨⟨_, hmem⟩, _, _⟩ | b) | b))
    · exact e.elim
    · rfl
    · exact (Finset.notMem_empty _ hmem).elim
    · exact extWeight_inr ∅ m σ₀ b
    · rfl
  have hL_ext : loopTerm αU βU wU = 1 := by
    have hαU : ∀ u, αU (αU u) = u := by
      rintro (z | z)
      · exact congrArg Sum.inl (hα₁ z)
      · exact congrArg Sum.inr (hα₂ z)
    have hβU : ∀ u, βU (βU u) = u := by
      rintro ((v | b) | (v | b))
      · exact v.elim
      · simp [βU]
      · simp only [βU, glueBeta_inr_inl]; exact congrArg (Sum.inr ∘ Sum.inl) (hβ₂ v)
      · simp [βU]
    let ePos := extPosEquiv seg hD₀ hseg hdisj hav
    let L := (extPosSet ∅ m seg).sort (· ≤ ·)
    have hnd := (extPosSet ∅ m seg).sort_nodup (· ≤ ·)
    have hsort := (extPosSet ∅ m seg).pairwise_sort (· ≤ ·)
    have hno := ext_no_between seg hseg hdisj hav
    let x₀ : EmptyGlueVert ∅ m := Sum.inr (Sum.inr (0, false))
    have hnext_seg (i : Fin m) : ∃ j : Fin m,
        cycNext L (seg i).2 = (seg j).1 ∧
        ((αU * βU) ^ 3) (Sum.inr (Sum.inr (i, false))) = Sum.inr (Sum.inr (j, false)) := by
      have hi_mem : (seg i).2 ∈ L := mem_extSort_seg_hi ∅ seg i
      have hnxt_mem : cycNext L (seg i).2 ∈ L := cycNext_mem hi_mem
      rcases hq : ePos.symm ⟨cycNext L (seg i).2, (Finset.mem_sort (· ≤ ·)).mp hnxt_mem⟩ with
        ⟨p, _⟩ | ⟨j, dj⟩
      · exact (Finset.notMem_empty _ p.2).elim
      · obtain ⟨hdj, hpos_j⟩ := ext_next_hi_inr seg hD₀ hseg hdisj hav hi_mem
          (seg_hi_ne_lo seg hD₀ hseg hdisj hav i) hq
        subst hdj
        have hβ_j : β₂ (Sum.inr (i, true)) = Sum.inr (j, false) := by
          have h1 := extBeta_inr seg hD₀ hseg hdisj hav i true
          simp only [↓reduceIte] at h1; rw [show ePos.symm _ = Sum.inr (j, false) from hq] at h1
          exact h1
        refine ⟨j, hpos_j, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
          pow_one, Equiv.Perm.mul_apply]
        change (fun z ↦ αU (βU z))^[3] (Sum.inr (Sum.inr (i, false))) = _
        rw [emptyGlue_step_seg3 ∅ hD₀ seg hseg hdisj hav σ₀ i false, Bool.not_false]
        change Sum.inr (extAlpha ∅ m σ₀ (Sum.inl (β₂ (Sum.inr (i, true))))) = _
        rw [hβ_j, extAlpha_inl_inr]
    have hreach_i (i : Fin m) : Sum.inr (Sum.inr (i, false)) ∈ compSet αU βU x₀ := by
      obtain ⟨N, _, hN⟩ := cycNext_transitive hnd (mem_extSort_seg_lo ∅ seg 0)
        (mem_extSort_seg_lo ∅ seg i)
      have h2N : ∀ (t : ℕ) (a : Fin m),
          ∃ b : Fin m, (cycNext L)^[2 * t] (seg a).1 = (seg b).1 ∧
            ((αU * βU) ^ (3 * t)) (Sum.inr (Sum.inr (a, false))) =
              Sum.inr (Sum.inr (b, false)) := fun t ↦ by
        induction t with
        | zero => intro a; exact ⟨a, rfl, rfl⟩
        | succ t iht =>
          intro a; obtain ⟨b, hb1, hb2⟩ := iht a; obtain ⟨c, hc1, hc2⟩ := hnext_seg b
          refine ⟨c, ?_, ?_⟩
          · rw [show 2 * (t + 1) = 1 + (1 + 2 * t) by omega,
              Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, hb1,
              cycNext_eq_of_no_between hsort hnd (mem_extSort_seg_lo ∅ seg b)
                (mem_extSort_seg_hi ∅ seg b) (hseg b) (hno b), hc1]
          · rw [show 3 * (t + 1) = 3 + 3 * t by omega, pow_add, Equiv.Perm.mul_apply, hb2, hc2]
      have hN_even : Even N := by
        by_contra hodd
        obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hodd
        obtain ⟨b, hb, _⟩ := h2N t 0
        rw [add_comm, Function.iterate_add_apply, Function.iterate_one, hb,
          cycNext_eq_of_no_between hsort hnd (mem_extSort_seg_lo ∅ seg b)
            (mem_extSort_seg_hi ∅ seg b) (hseg b) (hno b)] at hN
        exact seg_hi_ne_lo seg hD₀ hseg hdisj hav b i hN
      rcases hN_even with ⟨t, rfl⟩; rw [← two_mul] at hN
      obtain ⟨b, hb1, hb2⟩ := h2N t 0; rw [hN] at hb1
      have hbi : i = b := congrArg Prod.fst (Sum.inr.inj
        (extNodePos_injective seg hD₀ hseg hdisj hav
          (a₁ := Sum.inr (i, false)) (a₂ := Sum.inr (b, false)) (by
            rw [extNodePos_inr_false, extNodePos_inr_false]; exact hb1)))
      subst hbi; rw [compSet_def]
      exact Finset.mem_union_left _ (mem_permOrbit_iff.mpr ⟨3 * t, hb2⟩)
    have hreach_inl_true (i : Fin m) :
        Sum.inl (Sum.inr (i, true)) ∈ compSet αU βU x₀ := by
      rw [← compSet_eq_of_mem hαU hβU (hreach_i i)]
      have heq : Sum.inl (Sum.inr (i, true)) = (αU * βU) (Sum.inr (Sum.inr (i, false))) := by
        rw [Equiv.Perm.mul_apply]
        exact (emptyGlue_step_inr_inr ∅ hD₀ seg hseg hdisj hav σ₀ i false).symm
      rw [heq, compSet_def]; exact Finset.mem_union_left _ (mem_permOrbit_pow (αU * βU) _ 1)
    have hcomp_all : ∀ u, u ∈ compSet αU βU x₀ := by
      rintro ((⟨e⟩ | ⟨i, d⟩) | ((⟨⟨_, hmem⟩, _, _⟩ | ⟨i, d⟩) | ⟨i, d⟩))
      · exact e.elim
      · cases d
        · have hstep : αU (Sum.inl (Sum.inr (i, true))) = Sum.inl (Sum.inr (i, false)) := by
            simp [αU, emptyTangleAlpha_inr]
          rw [← hstep]; exact compSet_closed_alpha hαU hβU (hreach_inl_true i)
        · exact hreach_inl_true i
      · exact (Finset.notMem_empty _ hmem).elim
      · cases d
        · have hstep : αU (Sum.inr (Sum.inr (i, false))) =
              Sum.inr (Sum.inl (Sum.inr (i, false))) := by
            simp [αU, extAlpha_inr]
          rw [← hstep]; exact compSet_closed_alpha hαU hβU (hreach_i i)
        · rw [← compSet_eq_of_mem hαU hβU (hreach_inl_true i)]
          have heq : Sum.inr (Sum.inl (Sum.inr (i, true))) =
              (αU * βU) (Sum.inl (Sum.inr (i, true))) := by
            rw [Equiv.Perm.mul_apply]
            exact (emptyGlue_step_inl_inr ∅ hD₀ seg hseg hdisj hav σ₀ i true).symm
          rw [heq, compSet_def]; exact Finset.mem_union_left _ (mem_permOrbit_pow (αU * βU) _ 1)
      · cases d
        · exact hreach_i i
        · rw [← compSet_eq_of_mem hαU hβU (hreach_inl_true i)]
          have heq : Sum.inr (Sum.inr (i, true)) = βU (Sum.inl (Sum.inr (i, true))) := by
            simp [βU]
          rw [heq, ← compSet_beta hαU hβU]; exact mem_compSet_self αU βU _
    rw [show wU = 0 from funext hwU]
    refine loopTerm_eq_one_of_single_zero αU βU (Finset.card_le_one.mpr fun K₁ hK₁ K₂ hK₂ ↦ ?_)
    rw [loopComps_def] at hK₁ hK₂
    rcases Finset.mem_image.mp hK₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hK₂ with ⟨u₂, _, rfl⟩
    rw [compSet_eq_of_mem hαU hβU (hcomp_all u₁), compSet_eq_of_mem hαU hβU (hcomp_all u₂)]
  have hglue := loopTerm_glue (B := Fin m × Bool) hα₁ hβ₁ hα₂ hβ₂ (w₁ := 0) (w₂ := extWeight ∅ m σ₀)
  rw [closedPart_emptyTangle m, one_mul] at hglue
  have hglue' : loopTerm αU βU wU =
      closedPart (extAlpha ∅ m σ₀) (extBeta seg hD₀ hseg hdisj hav) (extWeight ∅ m σ₀) *
        loopTerm (Equiv.sumCongr (retBdry (emptyTangleAlpha m) 1 (emptyTangleAlpha_involutive m)
          (fun e ↦ e.elim)) (retBdry (extAlpha ∅ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
          (extAlpha_involutive ∅ m σ₀) (extBeta_involutive seg hD₀ hseg hdisj hav)))
          (Equiv.sumComm (Fin m × Bool) (Fin m × Bool))
          (Sum.elim (bdryWeight (extAlpha ∅ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
            (extWeight ∅ m σ₀)) (bdryWeight (emptyTangleAlpha m) 1 0)) := by
    convert hglue
  rw [hL_ext] at hglue'
  rw [loopTerm_empty (diagramAlpha ∅ σ₀) (diagramBeta hD₀) (diagramWeight ∅ σ₀)]
  exact hglue'

private lemma ext_fwd_walk {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) :
    let stepU := fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z)
    let L := (extPosSet D₀ m seg).sort (· ≤ ·)
    let P : ℕ → Bool := fun x ↦ decide (x ∈ componentPositions D₀ 0)
    ∀ (t : ℕ) (i : Fin m), 2 ≤ t →
      (∀ j, j < t → P ((cycNext L)^[j] (seg i).1) = false) →
      P ((cycNext L)^[t] (seg i).1) = true →
      ∃ r ≥ 1, ∃ p' : ↥D₀ × Bool,
        endptPos (p'.1.1, p'.2) = (cycNext L)^[t] (seg i).1 ∧
        (∀ j, j < r → emptyGlueWeight D₀ m σ₀ (stepU^[j] (Sum.inr (Sum.inr (i, false)))) = 0 ∧
          ∀ v, stepU^[j] (Sum.inr (Sum.inr (i, false))) ≠ emptyGlueEmb v) ∧
        stepU^[r] (Sum.inr (Sum.inr (i, false))) =
          emptyGlueEmb (diagramAlpha D₀ σ₀ (p'.1, p'.2, false)) := by
  classical
  intro stepU L P t
  let ePos := extPosEquiv seg hD₀ hseg hdisj hav
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have hsort := (extPosSet D₀ m seg).pairwise_sort (· ≤ ·)
  have hno := ext_no_between seg hseg hdisj hav
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i ht2 hbad hhit
    have ha : (seg i).1 ∈ L := mem_extSort_seg_lo D₀ seg i
    have hb : (seg i).2 ∈ L := mem_extSort_seg_hi D₀ seg i
    have h2 : (cycNext L)^[2] (seg i).1 = cycNext L (seg i).2 := by
      rw [Function.iterate_succ_apply', Function.iterate_one,
        cycNext_eq_of_no_between hsort hnd ha hb (hseg i) (hno i)]
    have hs1 : stepU^[1] (Sum.inr (Sum.inr (i, false))) = Sum.inl (Sum.inr (i, true)) := by
      rw [Function.iterate_one]; exact emptyGlue_step_inr_inr D₀ hD₀ seg hseg hdisj hav σ₀ i false
    have hs2 : stepU^[2] (Sum.inr (Sum.inr (i, false))) =
        Sum.inr (Sum.inl (Sum.inr (i, true))) :=
      emptyGlue_step_seg2 D₀ hD₀ seg hseg hdisj hav σ₀ i false
    have hs3_base := emptyGlue_step_seg3 D₀ hD₀ seg hseg hdisj hav σ₀ i false
    simp only [Bool.not_false] at hs3_base
    have hβ_i := extBeta_inr seg hD₀ hseg hdisj hav i true
    simp only [↓reduceIte] at hβ_i
    rcases hq : ePos.symm ⟨cycNext L (seg i).2, (Finset.mem_sort (· ≤ ·)).mp
        (cycNext_mem hb)⟩ with p' | ⟨j₀, dj₀⟩
    · have hp'_pos : endptPos (p'.1.1, p'.2) = cycNext L (seg i).2 := by
        have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
        dsimp only at hval; rw [extNodePos_inl] at hval; exact hval
      have ht_eq : t = 2 := by
        by_contra hgt
        have h2bad := hbad 2 (by omega)
        dsimp only [P] at h2bad
        rw [h2, ← hp'_pos, decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at h2bad
        cases h2bad
      subst ht_eq
      refine ⟨3, by omega, p', by rw [h2, hp'_pos], fun j hj ↦ ?_, ?_⟩
      · interval_cases j
        · exact ⟨rfl, fun _ h ↦ by cases h⟩
        · rw [hs1]; exact ⟨rfl, fun _ h ↦ by cases h⟩
        · rw [hs2]; exact ⟨extWeight_inr D₀ m σ₀ _, fun _ h ↦ by cases h⟩
      · change (fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[3] _ =
        _
        rw [hs3_base, hβ_i, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inl p' from hq,
          extAlpha_inl_inl]; rfl
    · obtain ⟨hdj₀, hpos_j₀⟩ := ext_next_hi_inr seg hD₀ hseg hdisj hav hb
        (seg_hi_ne_lo seg hD₀ hseg hdisj hav i) hq
      subst hdj₀
      have hsh : ∀ k, (cycNext L)^[k + 2] (seg i).1 = (cycNext L)^[k] (seg j₀).1 := fun k ↦ by
        rw [Function.iterate_add_apply, h2, hpos_j₀]
      have ht_gt : 2 < t := by
        by_contra hle; have hteq : t = 2 := by omega
        dsimp only [P] at hhit
        rw [hteq, h2, hpos_j₀, decide_eq_false (by
          rw [← extNodePos_inr_false (D₀ := D₀) seg j₀]
          exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav j₀ false)] at hhit
        cases hhit
      have ht4 : 2 ≤ t - 2 := by
        by_contra hlt; have hteq : t = 3 := by omega
        have ht3 : (cycNext L)^[t] (seg i).1 = (seg j₀).2 := by
          rw [show t = 1 + 2 by omega, hsh 1, Function.iterate_one]
          exact cycNext_eq_of_no_between hsort hnd (mem_extSort_seg_lo D₀ seg j₀)
            (mem_extSort_seg_hi D₀ seg j₀) (hseg j₀) (hno j₀)
        dsimp only [P] at hhit
        rw [ht3, decide_eq_false (by
          rw [← extNodePos_inr_true (D₀ := D₀) seg j₀]
          exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav j₀ true)] at hhit
        cases hhit
      obtain ⟨r', _, p', hp'1, hp'2, hp'3⟩ := ih (t - 2) (by omega) j₀ ht4
        (fun j hj ↦ by rw [← hsh j]; exact hbad (j + 2) (by omega))
        (by rw [← hsh (t - 2), Nat.sub_add_cancel (by omega)]; exact hhit)
      have hs3 : stepU^[3] (Sum.inr (Sum.inr (i, false))) = Sum.inr (Sum.inr (j₀, false)) := by
        change (fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[3] _ =
          _
        rw [hs3_base, hβ_i,
          show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inr (j₀, false) from hq,
          extAlpha_inl_inr]
      refine ⟨r' + 3, by omega, p',
        by rw [← hsh (t - 2), Nat.sub_add_cancel (by omega)] at hp'1; exact hp'1,
        fun j hj ↦ ?_, ?_⟩
      · by_cases hj3 : j < 3
        · interval_cases j
          · exact ⟨rfl, fun _ h ↦ by cases h⟩
          · rw [hs1]; exact ⟨rfl, fun _ h ↦ by cases h⟩
          · rw [hs2]; exact ⟨extWeight_inr D₀ m σ₀ _, fun _ h ↦ by cases h⟩
        · rw [show j = (j - 3) + 3 by omega, Function.iterate_add_apply, hs3]
          exact hp'2 (j - 3) (by omega)
      · rw [Function.iterate_add_apply, hs3]; exact hp'3

private lemma ext_bwd_walk {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) :
    let stepU := fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z)
    let L := (extPosSet D₀ m seg).sort (· ≤ ·)
    let P : ℕ → Bool := fun x ↦ decide (x ∈ componentPositions D₀ 0)
    ∀ (t : ℕ) (i : Fin m), 2 ≤ t →
      (∀ j, j < t → P ((cycPrev L)^[j] (seg i).2) = false) →
      P ((cycPrev L)^[t] (seg i).2) = true →
      ∃ r ≥ 1, ∃ p' : ↥D₀ × Bool,
        endptPos (p'.1.1, p'.2) = (cycPrev L)^[t] (seg i).2 ∧
        (∀ j, j < r → emptyGlueWeight D₀ m σ₀ (stepU^[j] (Sum.inr (Sum.inr (i, true)))) = 0 ∧
          ∀ v, stepU^[j] (Sum.inr (Sum.inr (i, true))) ≠ emptyGlueEmb v) ∧
        stepU^[r] (Sum.inr (Sum.inr (i, true))) =
          emptyGlueEmb (diagramAlpha D₀ σ₀ (p'.1, p'.2, true)) := by
  classical
  intro stepU L P t
  let ePos := extPosEquiv seg hD₀ hseg hdisj hav
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have hsort := (extPosSet D₀ m seg).pairwise_sort (· ≤ ·)
  have hno := ext_no_between seg hseg hdisj hav
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i ht2 hbad hhit
    have ha : (seg i).1 ∈ L := mem_extSort_seg_lo D₀ seg i
    have hb : (seg i).2 ∈ L := mem_extSort_seg_hi D₀ seg i
    have h2 : (cycPrev L)^[2] (seg i).2 = cycPrev L (seg i).1 := by
      rw [Function.iterate_succ_apply', Function.iterate_one,
        cycPrev_eq_of_no_between hsort hnd ha hb (hseg i) (hno i)]
    have hs1 : stepU^[1] (Sum.inr (Sum.inr (i, true))) = Sum.inl (Sum.inr (i, false)) := by
      rw [Function.iterate_one]; exact emptyGlue_step_inr_inr D₀ hD₀ seg hseg hdisj hav σ₀ i true
    have hs2 : stepU^[2] (Sum.inr (Sum.inr (i, true))) =
        Sum.inr (Sum.inl (Sum.inr (i, false))) :=
      emptyGlue_step_seg2 D₀ hD₀ seg hseg hdisj hav σ₀ i true
    have hs3_base := emptyGlue_step_seg3 D₀ hD₀ seg hseg hdisj hav σ₀ i true
    simp only [Bool.not_true] at hs3_base
    have hβ_i := extBeta_inr seg hD₀ hseg hdisj hav i false
    simp only [Bool.false_eq_true, ↓reduceIte] at hβ_i
    rcases hq : ePos.symm ⟨cycPrev L (seg i).1, (Finset.mem_sort (· ≤ ·)).mp
        (cycPrev_mem ha)⟩ with p' | ⟨j₀, dj₀⟩
    · have hp'_pos : endptPos (p'.1.1, p'.2) = cycPrev L (seg i).1 := by
        have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
        dsimp only at hval; rw [extNodePos_inl] at hval; exact hval
      have ht_eq : t = 2 := by
        by_contra hgt
        have h2bad := hbad 2 (by omega)
        dsimp only [P] at h2bad
        rw [h2, ← hp'_pos, decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at h2bad
        cases h2bad
      subst ht_eq
      refine ⟨3, by omega, p', by rw [h2, hp'_pos], fun j hj ↦ ?_, ?_⟩
      · interval_cases j
        · exact ⟨rfl, fun _ h ↦ by cases h⟩
        · rw [hs1]; exact ⟨rfl, fun _ h ↦ by cases h⟩
        · rw [hs2]; exact ⟨extWeight_inr D₀ m σ₀ _, fun _ h ↦ by cases h⟩
      · change (fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[3] _ =
        _
        rw [hs3_base, hβ_i, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inl p' from hq,
          extAlpha_inl_inl]; rfl
    · obtain ⟨hdj₀, hpos_j₀⟩ := ext_prev_lo_inr seg hD₀ hseg hdisj hav ha
        (fun j ↦ (seg_hi_ne_lo seg hD₀ hseg hdisj hav j i).symm) hq
      subst hdj₀
      have hsh : ∀ k, (cycPrev L)^[k + 2] (seg i).2 = (cycPrev L)^[k] (seg j₀).2 := fun k ↦ by
        rw [Function.iterate_add_apply, h2, hpos_j₀]
      have ht_gt : 2 < t := by
        by_contra hle; have hteq : t = 2 := by omega
        dsimp only [P] at hhit
        rw [hteq, h2, hpos_j₀, decide_eq_false (by
          rw [← extNodePos_inr_true (D₀ := D₀) seg j₀]
          exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav j₀ true)] at hhit
        cases hhit
      have ht4 : 2 ≤ t - 2 := by
        by_contra hlt; have hteq : t = 3 := by omega
        have ht3 : (cycPrev L)^[t] (seg i).2 = (seg j₀).1 := by
          rw [show t = 1 + 2 by omega, hsh 1, Function.iterate_one]
          exact cycPrev_eq_of_no_between hsort hnd (mem_extSort_seg_lo D₀ seg j₀)
            (mem_extSort_seg_hi D₀ seg j₀) (hseg j₀) (hno j₀)
        dsimp only [P] at hhit
        rw [ht3, decide_eq_false (by
          rw [← extNodePos_inr_false (D₀ := D₀) seg j₀]
          exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav j₀ false)] at hhit
        cases hhit
      obtain ⟨r', _, p', hp'1, hp'2, hp'3⟩ := ih (t - 2) (by omega) j₀ ht4
        (fun j hj ↦ by rw [← hsh j]; exact hbad (j + 2) (by omega))
        (by rw [← hsh (t - 2), Nat.sub_add_cancel (by omega)]; exact hhit)
      have hs3 : stepU^[3] (Sum.inr (Sum.inr (i, true))) = Sum.inr (Sum.inr (j₀, true)) := by
        change (fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[3] _ =
          _
        rw [hs3_base, hβ_i,
          show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inr (j₀, true) from hq,
          extAlpha_inl_inr]
      refine ⟨r' + 3, by omega, p',
        by rw [← hsh (t - 2), Nat.sub_add_cancel (by omega)] at hp'1; exact hp'1,
        fun j hj ↦ ?_, ?_⟩
      · by_cases hj3 : j < 3
        · interval_cases j
          · exact ⟨rfl, fun _ h ↦ by cases h⟩
          · rw [hs1]; exact ⟨rfl, fun _ h ↦ by cases h⟩
          · rw [hs2]; exact ⟨extWeight_inr D₀ m σ₀ _, fun _ h ↦ by cases h⟩
        · rw [show j = (j - 3) + 3 by omega, Function.iterate_add_apply, hs3]
          exact hp'2 (j - 3) (by omega)
      · rw [Function.iterate_add_apply, hs3]; exact hp'3

private lemma ext_step_V_spec {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) :
    let stepU := fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z)
    ∀ v : ↥D₀ × Bool × Bool, ∃ k ≥ 1,
      (∀ j, 1 ≤ j → j < k → ∀ y, stepU^[j] (emptyGlueEmb v) ≠ emptyGlueEmb y) ∧
      stepU^[k] (emptyGlueEmb v) = emptyGlueEmb (diagramAlpha D₀ σ₀ (diagramBeta hD₀ v)) ∧
      (∑ j ∈ Finset.range k, emptyGlueWeight D₀ m σ₀ (stepU^[j] (emptyGlueEmb v))) =
        diagramWeight D₀ σ₀ v := by
  classical
  intro stepU
  rintro ⟨a, ih, d⟩
  let ePos := extPosEquiv seg hD₀ hseg hdisj hav
  let L := (extPosSet D₀ m seg).sort (· ≤ ·)
  let L₀ := (componentPositions D₀ 0).sort (· ≤ ·)
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have hsort := (extPosSet D₀ m seg).pairwise_sort (· ≤ ·)
  have hnd₀ := (componentPositions D₀ 0).sort_nodup (· ≤ ·)
  have hno := ext_no_between seg hseg hdisj hav
  let P : ℕ → Bool := fun x ↦ decide (x ∈ componentPositions D₀ 0)
  have hL₀_eq : L₀ = L.filter P := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h1 h2)
    · exact (componentPositions D₀ 0).pairwise_sort (· ≤ ·)
    · exact hsort.filter _
    · refine (List.perm_ext_iff_of_nodup hnd₀ (hnd.filter _)).mpr fun x ↦ ?_
      simp only [P, Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
      refine ⟨fun hx ↦ ⟨?_, hx⟩, fun hx ↦ hx.2⟩
      rw [extPosSet_def]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  let p := endptPos (a.1, ih)
  have hp_mem : p ∈ L := mem_extSort_inl D₀ seg (a, ih)
  have hPx : P p = true := decide_eq_true (endptPos_mem_componentPositions a ih)
  cases d
  · obtain ⟨k_L, hkL1, hLbad, hLhit⟩ := cycPrev_filter_reach hnd P hp_mem hPx
    have hβ1 := extBeta_inl seg hD₀ hseg hdisj hav a ih false
    simp only [Bool.false_eq_true, ↓reduceIte] at hβ1
    rcases hq : ePos.symm ⟨cycPrev L p, (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem hp_mem)⟩ with
        p' | ⟨i₀, di₀⟩
    · have hp'_pos : endptPos (p'.1.1, p'.2) = cycPrev L p := by
        have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
        dsimp only at hval; rw [extNodePos_inl] at hval; exact hval
      have hkL_eq : k_L = 1 := by
        by_contra hne1
        have h1 := hLbad 1 le_rfl (by omega)
        dsimp only [P] at h1
        rw [Function.iterate_one, ← hp'_pos,
          decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at h1
        cases h1
      have hq_diag : (posEquiv hD₀).symm ⟨cycPrev L₀ p,
          (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))⟩ = p' := by
        rw [posEquiv_symm_eq_iff]; dsimp only
        rw [hp'_pos, hL₀_eq]; dsimp only [L]; rw [← hLhit, hkL_eq, Function.iterate_one]
      refine ⟨1, le_rfl, fun _ hj1 hj2 ↦ by omega, ?_, by simp [emptyGlueWeight, extWeight_inl]⟩
      rw [Function.iterate_one]
      change emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav
        (Sum.inr (Sum.inl (Sum.inl (a, ih, false))))) = _
      rw [emptyGlue_step_inr_inl D₀ hD₀ seg hseg hdisj hav σ₀ (Sum.inl (a, ih, false)),
        hβ1, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inl p' from hq,
        extAlpha_inl_inl, diagramBeta_false hD₀ a ih]; dsimp only; rw [hq_diag]; rfl
    · obtain ⟨hdi₀, hpos_i₀⟩ := ext_prev_lo_inr seg hD₀ hseg hdisj hav hp_mem (fun j ↦ by
        rw [← extNodePos_inr_true (D₀ := D₀) seg j]
        exact inl_ne_seg seg hD₀ hseg hdisj hav (a, ih) j true) hq
      subst hdi₀
      have hstep1 : stepU^[1] (emptyGlueEmb (a, ih, false)) = Sum.inr (Sum.inr (i₀, true)) := by
        rw [Function.iterate_one]
        change emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav
          (Sum.inr (Sum.inl (Sum.inl (a, ih, false))))) = _
        rw [emptyGlue_step_inr_inl D₀ hD₀ seg hseg hdisj hav σ₀ (Sum.inl (a, ih, false)),
          hβ1, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inr (i₀, true) from hq,
          extAlpha_inl_inr]
      have hsh : ∀ j, (cycPrev L)^[j + 1] p = (cycPrev L)^[j] (seg i₀).2 := fun j ↦ by
        rw [Function.iterate_add_apply, Function.iterate_one, hpos_i₀]
      have hkL_gt : 1 < k_L := by
        by_contra hle; have hkeq : k_L = 1 := by omega
        rw [hkeq, Function.iterate_one, hpos_i₀, ← hL₀_eq] at hLhit
        have hmem0 : cycPrev L₀ p ∈ componentPositions D₀ 0 :=
          (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
        rw [← hLhit, ← extNodePos_inr_true (D₀ := D₀) seg i₀] at hmem0
        exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav i₀ true hmem0
      have hkL3 : 2 ≤ k_L - 1 := by
        by_contra hlt; have hkeq : k_L = 2 := by omega
        have hk2 : (cycPrev L)^[k_L] p = (seg i₀).1 := by
          rw [show k_L = 1 + 1 by omega, hsh 1, Function.iterate_one]
          exact cycPrev_eq_of_no_between hsort hnd (mem_extSort_seg_lo D₀ seg i₀)
            (mem_extSort_seg_hi D₀ seg i₀) (hseg i₀) (hno i₀)
        rw [hk2, ← hL₀_eq] at hLhit
        have hmem0 : cycPrev L₀ p ∈ componentPositions D₀ 0 :=
          (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
        rw [← hLhit, ← extNodePos_inr_false (D₀ := D₀) seg i₀] at hmem0
        exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav i₀ false hmem0
      have hhit_seg : P ((cycPrev L)^[k_L - 1] (seg i₀).2) = true := by
        rw [← hsh (k_L - 1), Nat.sub_add_cancel (by omega), hLhit, ← hL₀_eq]
        exact decide_eq_true ((Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem
          ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih))))
      obtain ⟨r, _, p', hp'1, hp'2, hp'3⟩ := ext_bwd_walk seg hD₀ hseg hdisj hav σ₀ (k_L - 1) i₀
        hkL3 (fun j hj ↦ by rw [← hsh j]; exact hLbad (j + 1) (by omega) (by omega)) hhit_seg
      have hq_diag : (posEquiv hD₀).symm ⟨cycPrev L₀ p,
          (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))⟩ = p' := by
        rw [posEquiv_symm_eq_iff]; dsimp only
        rw [hp'1, ← hsh (k_L - 1), Nat.sub_add_cancel (by omega), hLhit, ← hL₀_eq]
      refine ⟨1 + r, by omega, fun j hj1 hj2 y heq ↦ ?_, ?_, ?_⟩
      · rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, hstep1] at heq
        exact (hp'2 (j - 1) (by omega)).2 y heq
      · rw [add_comm, Function.iterate_add_apply, hstep1, hp'3, diagramBeta_false hD₀ a ih]
        dsimp only; rw [hq_diag]
      · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) (fun j hj hj0 ↦ by
          rw [Finset.mem_range] at hj
          rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, hstep1]
          exact (hp'2 (j - 1) (by omega)).1)]
        exact extWeight_inl D₀ m σ₀ (a, ih, false)
  · obtain ⟨k_L, hkL1, hLbad, hLhit⟩ := cycNext_filter_reach hnd P hp_mem hPx
    have hβ1 := extBeta_inl seg hD₀ hseg hdisj hav a ih true
    simp only [↓reduceIte] at hβ1
    rcases hq : ePos.symm ⟨cycNext L p, (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem hp_mem)⟩ with
        p' | ⟨i₀, di₀⟩
    · have hp'_pos : endptPos (p'.1.1, p'.2) = cycNext L p := by
        have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
        dsimp only at hval; rw [extNodePos_inl] at hval; exact hval
      have hkL_eq : k_L = 1 := by
        by_contra hne1
        have h1 := hLbad 1 le_rfl (by omega)
        dsimp only [P] at h1
        rw [Function.iterate_one, ← hp'_pos,
          decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at h1
        cases h1
      have hq_diag : (posEquiv hD₀).symm ⟨cycNext L₀ p,
          (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))⟩ = p' := by
        rw [posEquiv_symm_eq_iff]; dsimp only
        rw [hp'_pos, hL₀_eq]; dsimp only [L]; rw [← hLhit, hkL_eq, Function.iterate_one]
      refine ⟨1, le_rfl, fun _ hj1 hj2 ↦ by omega, ?_, by simp [emptyGlueWeight, extWeight_inl]⟩
      rw [Function.iterate_one]
      change emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav
        (Sum.inr (Sum.inl (Sum.inl (a, ih, true))))) = _
      rw [emptyGlue_step_inr_inl D₀ hD₀ seg hseg hdisj hav σ₀ (Sum.inl (a, ih, true)),
        hβ1, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inl p' from hq,
        extAlpha_inl_inl, diagramBeta_true hD₀ a ih]; dsimp only; rw [hq_diag]; rfl
    · obtain ⟨hdi₀, hpos_i₀⟩ := ext_next_hi_inr seg hD₀ hseg hdisj hav hp_mem (fun j ↦ by
        rw [← extNodePos_inr_false (D₀ := D₀) seg j]
        exact inl_ne_seg seg hD₀ hseg hdisj hav (a, ih) j false) hq
      subst hdi₀
      have hstep1 : stepU^[1] (emptyGlueEmb (a, ih, true)) = Sum.inr (Sum.inr (i₀, false)) := by
        rw [Function.iterate_one]
        change emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav
          (Sum.inr (Sum.inl (Sum.inl (a, ih, true))))) = _
        rw [emptyGlue_step_inr_inl D₀ hD₀ seg hseg hdisj hav σ₀ (Sum.inl (a, ih, true)),
          hβ1, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inr (i₀, false) from hq,
          extAlpha_inl_inr]
      have hsh : ∀ j, (cycNext L)^[j + 1] p = (cycNext L)^[j] (seg i₀).1 := fun j ↦ by
        rw [Function.iterate_add_apply, Function.iterate_one, hpos_i₀]
      have hkL_gt : 1 < k_L := by
        by_contra hle; have hkeq : k_L = 1 := by omega
        rw [hkeq, Function.iterate_one, hpos_i₀, ← hL₀_eq] at hLhit
        have hmem0 : cycNext L₀ p ∈ componentPositions D₀ 0 :=
          (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
        rw [← hLhit, ← extNodePos_inr_false (D₀ := D₀) seg i₀] at hmem0
        exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav i₀ false hmem0
      have hkL3 : 2 ≤ k_L - 1 := by
        by_contra hlt; have hkeq : k_L = 2 := by omega
        have hk2 : (cycNext L)^[k_L] p = (seg i₀).2 := by
          rw [show k_L = 1 + 1 by omega, hsh 1, Function.iterate_one]
          exact cycNext_eq_of_no_between hsort hnd (mem_extSort_seg_lo D₀ seg i₀)
            (mem_extSort_seg_hi D₀ seg i₀) (hseg i₀) (hno i₀)
        rw [hk2, ← hL₀_eq] at hLhit
        have hmem0 : cycNext L₀ p ∈ componentPositions D₀ 0 :=
          (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))
        rw [← hLhit, ← extNodePos_inr_true (D₀ := D₀) seg i₀] at hmem0
        exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav i₀ true hmem0
      have hhit_seg : P ((cycNext L)^[k_L - 1] (seg i₀).1) = true := by
        rw [← hsh (k_L - 1), Nat.sub_add_cancel (by omega), hLhit, ← hL₀_eq]
        exact decide_eq_true ((Finset.mem_sort (· ≤ ·)).mp (cycNext_mem
          ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih))))
      obtain ⟨r, _, p', hp'1, hp'2, hp'3⟩ := ext_fwd_walk seg hD₀ hseg hdisj hav σ₀ (k_L - 1) i₀
        hkL3 (fun j hj ↦ by rw [← hsh j]; exact hLbad (j + 1) (by omega) (by omega)) hhit_seg
      have hq_diag : (posEquiv hD₀).symm ⟨cycNext L₀ p,
          (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions a ih)))⟩ = p' := by
        rw [posEquiv_symm_eq_iff]; dsimp only
        rw [hp'1, ← hsh (k_L - 1), Nat.sub_add_cancel (by omega), hLhit, ← hL₀_eq]
      refine ⟨1 + r, by omega, fun j hj1 hj2 y heq ↦ ?_, ?_, ?_⟩
      · rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, hstep1] at heq
        exact (hp'2 (j - 1) (by omega)).2 y heq
      · rw [add_comm, Function.iterate_add_apply, hstep1, hp'3, diagramBeta_true hD₀ a ih]
        dsimp only; rw [hq_diag]
      · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) (fun j hj hj0 ↦ by
          rw [Finset.mem_range] at hj
          rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, hstep1]
          exact (hp'2 (j - 1) (by omega)).1)]
        exact extWeight_inl D₀ m σ₀ (a, ih, true)

private lemma ext_reach_seg_fwd {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) {b₀ : GaussArrow 1} (hb₀ : b₀ ∈ D₀) (i : Fin m) :
    ∃ n v, (fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[n]
      (emptyGlueEmb v) = Sum.inr (Sum.inr (i, false)) := by
  classical
  let stepU := fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z)
  let ePos := extPosEquiv seg hD₀ hseg hdisj hav
  let L := (extPosSet D₀ m seg).sort (· ≤ ·)
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have hsort := (extPosSet D₀ m seg).pairwise_sort (· ≤ ·)
  have hno := ext_no_between seg hseg hdisj hav
  let P : ℕ → Bool := fun x ↦ decide (x ∈ componentPositions D₀ 0)
  let p₀ := endptPos (b₀, false)
  have hp₀_L : p₀ ∈ L := mem_extSort_inl D₀ seg (⟨b₀, hb₀⟩, false)
  have hi_L : (seg i).1 ∈ L := mem_extSort_seg_lo D₀ seg i
  obtain ⟨K_rev, _, hK_rev⟩ := cycNext_transitive (List.nodup_reverse.mpr hnd)
    (List.mem_reverse.mpr hi_L) (List.mem_reverse.mpr hp₀_L)
  have hex_m : ∃ m ≥ 1, P ((cycPrev L)^[m] (seg i).1) = true := by
    have hrev_eq : ∀ s, (cycPrev L)^[s] (seg i).1 = (cycNext L.reverse)^[s] (seg i).1 := fun s ↦ by
      induction s with
      | zero => rfl
      | succ s ihs =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihs]
        exact cycPrev_eq_cycNext_reverse hnd (ihs ▸ cycPrev_pow_mem hi_L s)
    by_cases hK0 : K_rev = 0
    · subst hK0; simp only [Function.iterate_zero, id_eq] at hK_rev
      exfalso; exact inl_ne_seg seg hD₀ hseg hdisj hav (⟨b₀, hb₀⟩, false) i false (by
        rw [extNodePos_inr_false]; exact hK_rev.symm)
    · exact ⟨K_rev, Nat.pos_of_ne_zero hK0, by
        rw [hrev_eq K_rev, hK_rev]
        exact decide_eq_true (endptPos_mem_componentPositions ⟨b₀, hb₀⟩ false)⟩
  let m_min := Nat.find hex_m
  have hm_spec := Nat.find_spec hex_m
  have hm_pos : 1 ≤ m_min := hm_spec.1
  have hm_min : ∀ j, 1 ≤ j → j < m_min → P ((cycPrev L)^[j] (seg i).1) = false := by
    intro j hj1 hj2
    have hno_j := Nat.find_min hex_m hj2
    push Not at hno_j
    cases hP : P ((cycPrev L)^[j] (seg i).1)
    · rfl
    · exact (hno_j hj1 hP).elim
  have hp_start_mem : (cycPrev L)^[m_min] (seg i).1 ∈ componentPositions D₀ 0 :=
    decide_eq_true_iff.mp hm_spec.2
  let q_s := (posEquiv hD₀).symm ⟨_, hp_start_mem⟩
  have hq_s_pos : endptPos (q_s.1.1, q_s.2) = (cycPrev L)^[m_min] (seg i).1 :=
    endptPos_posEquiv_symm hD₀ _
  have hstep_walk : ∀ (t : ℕ) (a_i : Fin m),
      (∀ j, 1 ≤ j → j ≤ t → P ((cycNext L)^[j] (seg a_i).1) = false) →
      (cycNext L)^[t] (seg a_i).1 = (seg i).1 →
      ∃ n, stepU^[n] (Sum.inr (Sum.inr (a_i, false))) = Sum.inr (Sum.inr (i, false)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih_t =>
      intro a_i hbad_t hhit_t
      by_cases ht0 : t = 0
      · subst ht0
        have hai : a_i = i := congrArg Prod.fst (Sum.inr.inj
          (extNodePos_injective seg hD₀ hseg hdisj hav
            (a₁ := Sum.inr (a_i, false)) (a₂ := Sum.inr (i, false)) (by
              rw [extNodePos_inr_false, extNodePos_inr_false]; exact hhit_t)))
        subst hai; exact ⟨0, rfl⟩
      · have ha_L : (seg a_i).1 ∈ L := mem_extSort_seg_lo D₀ seg a_i
        have hb_L : (seg a_i).2 ∈ L := mem_extSort_seg_hi D₀ seg a_i
        have h1_eq : (cycNext L)^[1] (seg a_i).1 = (seg a_i).2 := by
          rw [Function.iterate_one]; exact cycNext_eq_of_no_between hsort hnd ha_L hb_L (hseg a_i)
            (hno a_i)
        have ht1 : t ≠ 1 := fun h1 ↦ by
          rw [h1, h1_eq] at hhit_t
          exact seg_hi_ne_lo seg hD₀ hseg hdisj hav a_i i hhit_t
        have ht2 : 2 ≤ t := by omega
        have h2_eq : (cycNext L)^[2] (seg a_i).1 = cycNext L (seg a_i).2 := by
          rw [Function.iterate_succ_apply', h1_eq]
        have h2_mem : cycNext L (seg a_i).2 ∈ L := cycNext_mem hb_L
        have h2_not : P (cycNext L (seg a_i).2) = false := by
          rw [← h2_eq]; exact hbad_t 2 (by omega) ht2
        rcases hq : ePos.symm ⟨cycNext L (seg a_i).2,
            (Finset.mem_sort (· ≤ ·)).mp h2_mem⟩ with p' | ⟨j₀, dj₀⟩
        · exfalso
          have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
          dsimp only at hval; rw [extNodePos_inl] at hval; dsimp only [P] at h2_not
          rw [← hval, decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at h2_not
          cases h2_not
        · obtain ⟨hdj₀, hpos_j₀⟩ := ext_next_hi_inr seg hD₀ hseg hdisj hav hb_L
            (seg_hi_ne_lo seg hD₀ hseg hdisj hav a_i) hq
          subst hdj₀
          have hβ_i := extBeta_inr seg hD₀ hseg hdisj hav a_i true
          simp only [↓reduceIte] at hβ_i
          have hs3 : stepU^[3] (Sum.inr (Sum.inr (a_i, false))) =
              Sum.inr (Sum.inr (j₀, false)) := by
            change (fun z ↦ emptyGlueAlpha D₀ m σ₀
              (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[3] _ = _
            rw [emptyGlue_step_seg3 D₀ hD₀ seg hseg hdisj hav σ₀ a_i false, Bool.not_false,
              hβ_i, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inr (j₀, false) from hq,
              extAlpha_inl_inr]
          have hsh : ∀ k, (cycNext L)^[k + 2] (seg a_i).1 = (cycNext L)^[k] (seg j₀).1 := fun k ↦ by
            rw [Function.iterate_add_apply, h2_eq, hpos_j₀]
          obtain ⟨n', hn'⟩ := ih_t (t - 2) (by omega) j₀
            (fun j hj1 hj2 ↦ by rw [← hsh j]; exact hbad_t (j + 2) (by omega) (by omega))
            (by rw [← hsh (t - 2), Nat.sub_add_cancel ht2]; exact hhit_t)
          exact ⟨n' + 3, by rw [Function.iterate_add_apply, hs3]; exact hn'⟩
  have hfirst : cycNext L (endptPos (q_s.1.1, q_s.2)) = (cycPrev L)^[m_min - 1] (seg i).1 := by
    rw [hq_s_pos]
    conv_lhs => rw [show m_min = (m_min - 1) + 1 by omega]
    rw [Function.iterate_succ_apply', cycNext_cycPrev hnd (cycPrev_pow_mem hi_L (m_min - 1))]
  have hfirst_not : P (cycNext L (endptPos (q_s.1.1, q_s.2))) = false := by
    rw [hfirst]
    by_cases hm1 : m_min = 1
    · rw [hm1]; simp only [Nat.sub_self, Function.iterate_zero, id_eq]
      exact decide_eq_false (by
        rw [← extNodePos_inr_false (D₀ := D₀) seg i]
        exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav i false)
    · exact hm_min (m_min - 1) (by omega) (by omega)
  have hq_next_mem : cycNext L (endptPos (q_s.1.1, q_s.2)) ∈ L :=
    cycNext_mem (mem_extSort_inl D₀ seg q_s)
  rcases hq0 : ePos.symm ⟨cycNext L (endptPos (q_s.1.1, q_s.2)),
      (Finset.mem_sort (· ≤ ·)).mp hq_next_mem⟩ with p' | ⟨a₀, da₀⟩
  · exfalso
    have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq0
    dsimp only at hval; rw [extNodePos_inl] at hval; dsimp only [P] at hfirst_not
    rw [← hval, decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at hfirst_not
    cases hfirst_not
  · obtain ⟨hda₀, ha₀_pos⟩ := ext_next_hi_inr seg hD₀ hseg hdisj hav
        (mem_extSort_inl D₀ seg q_s) (fun j ↦ by
          rw [← extNodePos_inr_false (D₀ := D₀) seg j]
          exact inl_ne_seg seg hD₀ hseg hdisj hav q_s j false) hq0
    subst hda₀
    have hstep1 : stepU^[1] (emptyGlueEmb (q_s.1, q_s.2, true)) =
        Sum.inr (Sum.inr (a₀, false)) := by
      rw [Function.iterate_one]
      change emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav
        (Sum.inr (Sum.inl (Sum.inl (q_s.1, q_s.2, true))))) = _
      rw [emptyGlue_step_inr_inl D₀ hD₀ seg hseg hdisj hav σ₀ (Sum.inl (q_s.1, q_s.2, true))]
      have hβ1 := extBeta_inl seg hD₀ hseg hdisj hav q_s.1 q_s.2 true
      simp only [↓reduceIte] at hβ1
      rw [hβ1, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inr (a₀, false) from hq0,
        extAlpha_inl_inr]
    have hsh_fwd : ∀ j, (cycNext L)^[j] (seg a₀).1 =
        (cycNext L)^[j + 1] ((cycPrev L)^[m_min] (seg i).1) := fun j ↦ by
      rw [Function.iterate_add_apply, Function.iterate_one, ← hq_s_pos, ha₀_pos]
    obtain ⟨n_w, hn_w⟩ := hstep_walk (m_min - 1) a₀
      (fun j hj1 hj2 ↦ by
        rw [hsh_fwd j]
        have hrev_j : (cycNext L)^[j + 1] ((cycPrev L)^[m_min] (seg i).1) =
            (cycPrev L)^[m_min - (j + 1)] (seg i).1 := by
          conv_lhs => rw [show m_min = (j + 1) + (m_min - (j + 1)) by omega]
          rw [Function.iterate_add_apply (cycPrev L)]
          exact cycNext_pow_cycPrev_pow hnd (cycPrev_pow_mem hi_L (m_min - (j + 1))) (j + 1)
        rw [hrev_j]
        by_cases hj_end : j = m_min - 1
        · rw [hj_end, show m_min - (m_min - 1 + 1) = 0 by omega]
          exact decide_eq_false (by
            rw [← extNodePos_inr_false (D₀ := D₀) seg i]
            exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav i false)
        · exact hm_min (m_min - (j + 1)) (by omega) (by omega))
      (by
        rw [hsh_fwd (m_min - 1), Nat.sub_add_cancel hm_pos, cycNext_pow_cycPrev_pow hnd hi_L m_min])
    exact ⟨n_w + 1, (q_s.1, q_s.2, true), by rw [Function.iterate_add_apply, hstep1, hn_w]⟩

private lemma ext_reach_seg_bwd {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) {b₀ : GaussArrow 1} (hb₀ : b₀ ∈ D₀) (i : Fin m) :
    ∃ n v, (fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[n]
      (emptyGlueEmb v) = Sum.inr (Sum.inr (i, true)) := by
  classical
  let stepU := fun z ↦ emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z)
  let ePos := extPosEquiv seg hD₀ hseg hdisj hav
  let L := (extPosSet D₀ m seg).sort (· ≤ ·)
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have hsort := (extPosSet D₀ m seg).pairwise_sort (· ≤ ·)
  have hno := ext_no_between seg hseg hdisj hav
  let P : ℕ → Bool := fun x ↦ decide (x ∈ componentPositions D₀ 0)
  let p₀ := endptPos (b₀, false)
  have hp₀_L : p₀ ∈ L := mem_extSort_inl D₀ seg (⟨b₀, hb₀⟩, false)
  have hi_L : (seg i).2 ∈ L := mem_extSort_seg_hi D₀ seg i
  obtain ⟨K, _, hK⟩ := cycNext_transitive hnd hi_L hp₀_L
  have hex_m : ∃ m ≥ 1, P ((cycNext L)^[m] (seg i).2) = true := by
    by_cases hK0 : K = 0
    · subst hK0; simp only [Function.iterate_zero, id_eq] at hK
      exfalso; exact inl_ne_seg seg hD₀ hseg hdisj hav (⟨b₀, hb₀⟩, false) i true (by
        rw [extNodePos_inr_true]; exact hK.symm)
    · exact ⟨K, Nat.pos_of_ne_zero hK0,
        hK ▸ decide_eq_true (endptPos_mem_componentPositions ⟨b₀, hb₀⟩ false)⟩
  let m_min := Nat.find hex_m
  have hm_spec := Nat.find_spec hex_m
  have hm_pos : 1 ≤ m_min := hm_spec.1
  have hm_min : ∀ j, 1 ≤ j → j < m_min → P ((cycNext L)^[j] (seg i).2) = false := by
    intro j hj1 hj2
    have hno_j := Nat.find_min hex_m hj2
    push Not at hno_j
    cases hP : P ((cycNext L)^[j] (seg i).2)
    · rfl
    · exact (hno_j hj1 hP).elim
  have hp_end_mem : (cycNext L)^[m_min] (seg i).2 ∈ componentPositions D₀ 0 :=
    decide_eq_true_iff.mp hm_spec.2
  let q_e := (posEquiv hD₀).symm ⟨_, hp_end_mem⟩
  have hq_e_pos : endptPos (q_e.1.1, q_e.2) = (cycNext L)^[m_min] (seg i).2 :=
    endptPos_posEquiv_symm hD₀ _
  have hstep_walk : ∀ (t : ℕ) (a_i : Fin m),
      (∀ j, 1 ≤ j → j ≤ t → P ((cycPrev L)^[j] (seg a_i).2) = false) →
      (cycPrev L)^[t] (seg a_i).2 = (seg i).2 →
      ∃ n, stepU^[n] (Sum.inr (Sum.inr (a_i, true))) = Sum.inr (Sum.inr (i, true)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih_t =>
      intro a_i hbad_t hhit_t
      by_cases ht0 : t = 0
      · subst ht0
        have hai : a_i = i := congrArg Prod.fst (Sum.inr.inj
          (extNodePos_injective seg hD₀ hseg hdisj hav
            (a₁ := Sum.inr (a_i, true)) (a₂ := Sum.inr (i, true)) (by
              rw [extNodePos_inr_true, extNodePos_inr_true]; exact hhit_t)))
        subst hai; exact ⟨0, rfl⟩
      · have ha_L : (seg a_i).1 ∈ L := mem_extSort_seg_lo D₀ seg a_i
        have hb_L : (seg a_i).2 ∈ L := mem_extSort_seg_hi D₀ seg a_i
        have h1_eq : (cycPrev L)^[1] (seg a_i).2 = (seg a_i).1 := by
          rw [Function.iterate_one]; exact cycPrev_eq_of_no_between hsort hnd ha_L hb_L (hseg a_i)
            (hno a_i)
        have ht1 : t ≠ 1 := fun h1 ↦ by
          rw [h1, h1_eq] at hhit_t
          exact (seg_hi_ne_lo seg hD₀ hseg hdisj hav i a_i).symm hhit_t
        have ht2 : 2 ≤ t := by omega
        have h2_eq : (cycPrev L)^[2] (seg a_i).2 = cycPrev L (seg a_i).1 := by
          rw [Function.iterate_succ_apply', h1_eq]
        have h2_mem : cycPrev L (seg a_i).1 ∈ L := cycPrev_mem ha_L
        have h2_not : P (cycPrev L (seg a_i).1) = false := by
          rw [← h2_eq]; exact hbad_t 2 (by omega) ht2
        rcases hq : ePos.symm ⟨cycPrev L (seg a_i).1,
            (Finset.mem_sort (· ≤ ·)).mp h2_mem⟩ with p' | ⟨j₀, dj₀⟩
        · exfalso
          have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq
          dsimp only at hval; rw [extNodePos_inl] at hval; dsimp only [P] at h2_not
          rw [← hval, decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at h2_not
          cases h2_not
        · obtain ⟨hdj₀, hpos_j₀⟩ := ext_prev_lo_inr seg hD₀ hseg hdisj hav ha_L
            (fun j ↦ (seg_hi_ne_lo seg hD₀ hseg hdisj hav j a_i).symm) hq
          subst hdj₀
          have hβ_i := extBeta_inr seg hD₀ hseg hdisj hav a_i false
          simp only [Bool.false_eq_true, ↓reduceIte] at hβ_i
          have hs3 : stepU^[3] (Sum.inr (Sum.inr (a_i, true))) =
              Sum.inr (Sum.inr (j₀, true)) := by
            change (fun z ↦ emptyGlueAlpha D₀ m σ₀
              (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav z))^[3] _ = _
            rw [emptyGlue_step_seg3 D₀ hD₀ seg hseg hdisj hav σ₀ a_i true, Bool.not_true,
              hβ_i, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inr (j₀, true) from hq,
              extAlpha_inl_inr]
          have hsh : ∀ k, (cycPrev L)^[k + 2] (seg a_i).2 = (cycPrev L)^[k] (seg j₀).2 := fun k ↦ by
            rw [Function.iterate_add_apply, h2_eq, hpos_j₀]
          obtain ⟨n', hn'⟩ := ih_t (t - 2) (by omega) j₀
            (fun j hj1 hj2 ↦ by rw [← hsh j]; exact hbad_t (j + 2) (by omega) (by omega))
            (by rw [← hsh (t - 2), Nat.sub_add_cancel ht2]; exact hhit_t)
          exact ⟨n' + 3, by rw [Function.iterate_add_apply, hs3]; exact hn'⟩
  have hfirst : cycPrev L (endptPos (q_e.1.1, q_e.2)) = (cycNext L)^[m_min - 1] (seg i).2 := by
    rw [hq_e_pos]
    conv_lhs => rw [show m_min = (m_min - 1) + 1 by omega]
    rw [Function.iterate_succ_apply', cycPrev_cycNext hnd (cycNext_pow_mem hi_L (m_min - 1))]
  have hfirst_not : P (cycPrev L (endptPos (q_e.1.1, q_e.2))) = false := by
    rw [hfirst]
    by_cases hm1 : m_min = 1
    · rw [hm1]; simp only [Nat.sub_self, Function.iterate_zero, id_eq]
      exact decide_eq_false (by
        rw [← extNodePos_inr_true (D₀ := D₀) seg i]
        exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav i true)
    · exact hm_min (m_min - 1) (by omega) (by omega)
  have hq_prev_mem : cycPrev L (endptPos (q_e.1.1, q_e.2)) ∈ L :=
    cycPrev_mem (mem_extSort_inl D₀ seg q_e)
  rcases hq0 : ePos.symm ⟨cycPrev L (endptPos (q_e.1.1, q_e.2)),
      (Finset.mem_sort (· ≤ ·)).mp hq_prev_mem⟩ with p' | ⟨a₀, da₀⟩
  · exfalso
    have hval := (extPosEquiv_symm_eq_iff seg hD₀ hseg hdisj hav _ _).mp hq0
    dsimp only at hval; rw [extNodePos_inl] at hval; dsimp only [P] at hfirst_not
    rw [← hval, decide_eq_true (endptPos_mem_componentPositions p'.1 p'.2)] at hfirst_not
    cases hfirst_not
  · obtain ⟨hda₀, ha₀_pos⟩ := ext_prev_lo_inr seg hD₀ hseg hdisj hav
        (mem_extSort_inl D₀ seg q_e) (fun j ↦ by
          rw [← extNodePos_inr_true (D₀ := D₀) seg j]
          exact inl_ne_seg seg hD₀ hseg hdisj hav q_e j true) hq0
    subst hda₀
    have hstep1 : stepU^[1] (emptyGlueEmb (q_e.1, q_e.2, false)) =
        Sum.inr (Sum.inr (a₀, true)) := by
      rw [Function.iterate_one]
      change emptyGlueAlpha D₀ m σ₀ (emptyGlueBeta D₀ hD₀ seg hseg hdisj hav
        (Sum.inr (Sum.inl (Sum.inl (q_e.1, q_e.2, false))))) = _
      rw [emptyGlue_step_inr_inl D₀ hD₀ seg hseg hdisj hav σ₀ (Sum.inl (q_e.1, q_e.2, false))]
      have hβ1 := extBeta_inl seg hD₀ hseg hdisj hav q_e.1 q_e.2 false
      simp only [Bool.false_eq_true, ↓reduceIte] at hβ1
      rw [hβ1, show (extPosEquiv seg hD₀ hseg hdisj hav).symm _ = Sum.inr (a₀, true) from hq0,
        extAlpha_inl_inr]
    have hsh_bwd : ∀ j, (cycPrev L)^[j] (seg a₀).2 =
        (cycPrev L)^[j + 1] ((cycNext L)^[m_min] (seg i).2) := fun j ↦ by
      rw [Function.iterate_add_apply, Function.iterate_one, ← hq_e_pos, ha₀_pos]
    obtain ⟨n_w, hn_w⟩ := hstep_walk (m_min - 1) a₀
      (fun j hj1 hj2 ↦ by
        rw [hsh_bwd j]
        have hrev_j : (cycPrev L)^[j + 1] ((cycNext L)^[m_min] (seg i).2) =
            (cycNext L)^[m_min - (j + 1)] (seg i).2 := by
          conv_lhs => rw [show m_min = (j + 1) + (m_min - (j + 1)) by omega]
          rw [Function.iterate_add_apply (cycNext L)]
          exact cycPrev_pow_cycNext_pow hnd (cycNext_pow_mem hi_L (m_min - (j + 1))) (j + 1)
        rw [hrev_j]
        by_cases hj_end : j = m_min - 1
        · rw [hj_end, show m_min - (m_min - 1 + 1) = 0 by omega]
          exact decide_eq_false (by
            rw [← extNodePos_inr_true (D₀ := D₀) seg i]
            exact seg_endpoint_notMem_compPos seg hD₀ hseg hdisj hav i true)
        · exact hm_min (m_min - (j + 1)) (by omega) (by omega))
      (by
        rw [hsh_bwd (m_min - 1), Nat.sub_add_cancel hm_pos, cycPrev_pow_cycNext_pow hnd hi_L m_min])
    exact ⟨n_w + 1, (q_e.1, q_e.2, false), by rw [Function.iterate_add_apply, hstep1, hn_w]⟩

/-- Gluing factorization for an ambient well-formed `1`-component Gauss diagram `D₀` avoiding `m`
disjoint segments `seg`: the diagram `loopTerm` equals the interior exterior-tangle `closedPart`
times the boundary contraction against `emptyTangleAlpha m`. -/
lemma loopTerm_empty_glue_ext {D₀ : GaussDiagram 1} (hD₀ : D₀.IsWellFormed)
    {m : ℕ} [NeZero m] (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (σ₀ : D₀ → Bool) :
    loopTerm (diagramAlpha D₀ σ₀) (diagramBeta hD₀) (diagramWeight D₀ σ₀) =
      closedPart (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav) (extWeight D₀ m σ₀) *
        loopTerm (Equiv.sumCongr (retBdry (emptyTangleAlpha m) 1 (emptyTangleAlpha_involutive m)
          (fun e ↦ e.elim)) (retBdry (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
          (extAlpha_involutive D₀ m σ₀) (extBeta_involutive seg hD₀ hseg hdisj hav)))
          (Equiv.sumComm (Fin m × Bool) (Fin m × Bool))
          (Sum.elim (bdryWeight (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
            (extWeight D₀ m σ₀)) (bdryWeight (emptyTangleAlpha m) 1 0)) := by
  classical
  by_cases hne : D₀ = ∅
  · subst hne; exact loopTerm_empty_glue_ext_empty seg hseg hdisj σ₀
  · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    let α₁ := emptyTangleAlpha m
    let β₁ : Equiv.Perm Empty := 1
    let α₂ := extAlpha D₀ m σ₀
    let β₂ := extBeta seg hD₀ hseg hdisj hav
    have hα₁ := emptyTangleAlpha_involutive m
    have hβ₁ : ∀ e : Empty, β₁ (β₁ e) = e := fun e ↦ e.elim
    have hα₂ := extAlpha_involutive D₀ m σ₀
    have hβ₂ := extBeta_involutive seg hD₀ hseg hdisj hav
    let αU := emptyGlueAlpha D₀ m σ₀
    let βU := emptyGlueBeta D₀ hD₀ seg hseg hdisj hav
    let wU := emptyGlueWeight D₀ m σ₀
    have hαU : ∀ u, αU (αU u) = u := by
      rintro (z | z)
      · exact congrArg Sum.inl (hα₁ z)
      · exact congrArg Sum.inr (hα₂ z)
    have hβU : ∀ u, βU (βU u) = u := by
      rintro ((v | b) | (v | b))
      · exact v.elim
      · simp [βU]
      · simp only [βU, glueBeta_inr_inl]; exact congrArg (Sum.inr ∘ Sum.inl) (hβ₂ v)
      · simp [βU]
    have hemb : Function.Injective (emptyGlueEmb (D₀ := D₀) (m := m)) := fun _ _ h ↦
      Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))
    have hα_conj : ∀ v, αU (emptyGlueEmb v) = emptyGlueEmb (diagramAlpha D₀ σ₀ v) := fun v ↦ by
      simp [αU, emptyGlueEmb, extAlpha_inl_inl]
    have hV_spec := ext_step_V_spec seg hD₀ hseg hdisj hav σ₀
    let kFun : ↥D₀ × Bool × Bool → ℕ := fun v ↦ Classical.choose (hV_spec v)
    have hk_spec := fun v ↦ Classical.choose_spec (hV_spec v)
    let stepU := fun z ↦ αU (βU z)
    have hreach_fwd := fun i ↦ ext_reach_seg_fwd seg hD₀ hseg hdisj hav σ₀ hb₀ i
    have hreach_bwd := fun i ↦ ext_reach_seg_bwd seg hD₀ hseg hdisj hav σ₀ hb₀ i
    have htouch_from : ∀ u, ∃ n v, stepU^[n] (emptyGlueEmb v) = u := by
      rintro ((⟨e⟩ | ⟨i, d⟩) | ((v | ⟨i, d⟩) | ⟨i, d⟩))
      · exact e.elim
      · cases d
        · obtain ⟨n, v, hv⟩ := hreach_bwd i
          refine ⟨1 + n, v, ?_⟩
          rw [Function.iterate_add_apply, hv, Function.iterate_one]
          exact emptyGlue_step_inr_inr D₀ hD₀ seg hseg hdisj hav σ₀ i true
        · obtain ⟨n, v, hv⟩ := hreach_fwd i
          refine ⟨1 + n, v, ?_⟩
          rw [Function.iterate_add_apply, hv, Function.iterate_one]
          exact emptyGlue_step_inr_inr D₀ hD₀ seg hseg hdisj hav σ₀ i false
      · exact ⟨0, v, rfl⟩
      · cases d
        · obtain ⟨n, v, hv⟩ := hreach_bwd i
          refine ⟨2 + n, v, ?_⟩
          rw [Function.iterate_add_apply, hv]
          exact emptyGlue_step_seg2 D₀ hD₀ seg hseg hdisj hav σ₀ i true
        · obtain ⟨n, v, hv⟩ := hreach_fwd i
          refine ⟨2 + n, v, ?_⟩
          rw [Function.iterate_add_apply, hv]
          exact emptyGlue_step_seg2 D₀ hD₀ seg hseg hdisj hav σ₀ i false
      · cases d
        · exact hreach_fwd i
        · exact hreach_bwd i
    have htouch : ∀ u, ∃ n v, stepU^[n] u = emptyGlueEmb v := by
      intro u
      obtain ⟨n, v, hn⟩ := htouch_from u
      exact let ⟨m', hm'⟩ := step_reach_symm αU βU ⟨n, hn⟩; ⟨m', v, hm'⟩
    have hquot : loopTerm αU βU wU =
        loopTerm (diagramAlpha D₀ σ₀) (diagramBeta hD₀) (diagramWeight D₀ σ₀) :=
      loopTerm_of_segment_quotient hαU hβU (fun v ↦ diagramAlpha_involutive D₀ σ₀ v)
        (fun v ↦ diagramBeta_involutive hD₀ v) emptyGlueEmb hemb hα_conj kFun
        (fun v ↦ (hk_spec v).1) (fun v j hj1 hj2 y ↦ (hk_spec v).2.1 j hj1 hj2 y)
        (fun v ↦ (hk_spec v).2.2.1) (fun v ↦ (hk_spec v).2.2.2) htouch
    have hglue := loopTerm_glue (B := Fin m × Bool) hα₁ hβ₁ hα₂ hβ₂ (w₁ := 0) (w₂ :=
      extWeight D₀ m σ₀)
    rw [closedPart_emptyTangle m, one_mul] at hglue
    have hglue' : loopTerm αU βU wU =
        closedPart (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav) (extWeight D₀ m σ₀) *
          loopTerm (Equiv.sumCongr (retBdry (emptyTangleAlpha m) 1 (emptyTangleAlpha_involutive m)
            (fun e ↦ e.elim)) (retBdry (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
            (extAlpha_involutive D₀ m σ₀) (extBeta_involutive seg hD₀ hseg hdisj hav)))
            (Equiv.sumComm (Fin m × Bool) (Fin m × Bool))
            (Sum.elim (bdryWeight (extAlpha D₀ m σ₀) (extBeta seg hD₀ hseg hdisj hav)
              (extWeight D₀ m σ₀)) (bdryWeight (emptyTangleAlpha m) 1 0)) := by
      convert hglue
    rw [hquot] at hglue'
    exact hglue'

end EmptyTangleGlue

end PaperLib.KnotTheory.Virtual
