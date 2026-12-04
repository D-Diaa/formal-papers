/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowSegmentDecomp

import Mathlib.Tactic.Ring

/-!
# Local Tangle Involutions and Cyclic Position Embeddings

This module constructs the local tangle `(localAlpha, locBeta, localWeight)` for a finite set of
crossings `Lset` contained strictly inside `m` pairwise disjoint segments `seg`, proves the explicit
evaluation formula `locBeta_two_pts_seg` on two-point segments, and establishes the cyclic
position-list compatibility lemmas needed for finite-boundary gluing of `Lset ∪ D₀`. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Virtual.locPosSet`: union of circle positions of `Lset` and segment
  endpoints.
* `PaperLib.KnotTheory.Virtual.locNodePos`: position map on local tangle nodes.
* `PaperLib.KnotTheory.Virtual.locPosEquiv`: bijection between local node tags and `locPosSet`.
* `PaperLib.KnotTheory.Virtual.locBeta`: local tangle arc involution `β_loc`.
* `PaperLib.KnotTheory.Virtual.localAlpha`: local tangle smoothing involution `α_loc`.
* `PaperLib.KnotTheory.Virtual.localWeight`: local tangle vertex cusp weight.
* `PaperLib.KnotTheory.Virtual.allPosEquiv`: bijection between union tangle node tags and
  `extPosSet (Lset ∪ D₀) m seg`.

## Main results

* `PaperLib.KnotTheory.Virtual.cycPrev_no_lt`,
  `PaperLib.KnotTheory.Virtual.cycNext_no_lt`: interval avoidance bounds for `cycPrev` and
  `cycNext`.
* `PaperLib.KnotTheory.Virtual.locNodePos_injective`,
  `PaperLib.KnotTheory.Virtual.locBeta_involutive`,
  `PaperLib.KnotTheory.Virtual.locBeta_inl`,
  `PaperLib.KnotTheory.Virtual.locBeta_inr`,
  `PaperLib.KnotTheory.Virtual.locBeta_two_pts_seg`: injectivity, involutivity, and branch
  formulas for the local tangle operators.
* `PaperLib.KnotTheory.Virtual.disjoint_of_inside_avoids`,
  `PaperLib.KnotTheory.Virtual.allNodePos_injective`,
  `PaperLib.KnotTheory.Virtual.cycNext_ext_eq_all`,
  `PaperLib.KnotTheory.Virtual.cycPrev_ext_eq_all`,
  `PaperLib.KnotTheory.Virtual.cycNext_loc_eq_all`,
  `PaperLib.KnotTheory.Virtual.cycPrev_loc_eq_all`: disjointness and cyclic-order filter
  compatibility between `D₀`, `Lset`, and `Lset ∪ D₀`.

## References

* L. H. Kauffman, *Virtual knot theory* (1999), European Journal of Combinatorics 20, 663--690,
  doi:10.1006/eujc.1999.0314.
* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Ch. 1, 3, ISBN 978-0-387-98254-0.

## Tags

virtual knot, Gauss diagram, local tangle, cyclic order, arrow polynomial
-/

public section

open KnotTheory KnotTheory.Virtual

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 1: Cyclic Adjacency Bounds and Local Tangle Involutions -/

section LocalTangle

/-- In a sorted duplicate-free list `L`, `cycPrev L b = a` implies no element lies strictly between
`a` and `b` (or `a` is the maximum when `b ≤ a`). -/
lemma cycPrev_no_lt {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) (hL : L.Nodup)
    {a b : ℕ} (_ha : a ∈ L) (hb : b ∈ L) (h : cycPrev L b = a) :
    (a < b → ∀ c ∈ L, ¬(a < c ∧ c < b)) ∧ (b ≤ a → ∀ c ∈ L, c ≤ a) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hprev := cycPrev_getElem hL j hj
  rw [h] at hprev
  have hpw := List.pairwise_iff_getElem.mp hsort
  by_cases hj0 : j = 0
  · subst hj0
    have hidx : (0 + (L.length - 1)) % L.length = L.length - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hj Nat.zero_lt_one)]
    simp only [hidx] at hprev
    have hba : L[0] ≤ a := by
      rw [hprev]
      by_cases hlen : L.length = 1
      · simp [hlen]
      · exact hpw 0 (L.length - 1) hj (by omega) (by omega)
    refine ⟨fun hab ↦ (Nat.not_lt.mpr hba hab).elim, fun _ c hc ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [hprev]
    by_cases hke : k = L.length - 1
    · subst hke; exact le_rfl
    · exact hpw k (L.length - 1) hk (by omega) (by omega)
  · have hidx : (j + (L.length - 1)) % L.length = j - 1 := by
      rw [show j + (L.length - 1) = (j - 1) + L.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hidx] at hprev
    have hab : a ≤ L[j] := by rw [hprev]; exact hpw (j - 1) j (by omega) hj (by omega)
    have hne : a ≠ L[j] := by
      rw [hprev]; exact fun heq ↦ by
        have := (List.nodup_iff_injective_getElem.mp hL)
          (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j, hj⟩) heq
        simp only [Fin.mk.injEq] at this; omega
    have hlt : a < L[j] := lt_of_le_of_ne hab hne
    refine ⟨fun _ c hc ⟨hc1, hc2⟩ ↦ ?_, fun hba ↦ (Nat.not_lt.mpr hba hlt).elim⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk_gt : j - 1 < k := by
      by_contra hle; have hle' : k ≤ j - 1 := by omega
      have hle_val : L[k] ≤ a := by
        rw [hprev]
        rcases eq_or_lt_of_le hle' with rfl | hlt'
        · exact le_rfl
        · exact hpw k (j - 1) hk (by omega) hlt'
      omega
    have hk_lt : k < j := by
      by_contra hle; have hge : j ≤ k := by omega
      have hge_val : L[j] ≤ L[k] := by
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact le_rfl
        · exact hpw j k hj hk hlt'
      omega
    omega

/-- In a sorted duplicate-free list `L`, `cycNext L a = b` implies no element lies strictly between
`a` and `b` (or `[b, a]` spans the list when `b ≤ a`). -/
lemma cycNext_no_lt {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) (hL : L.Nodup)
    {a b : ℕ} (ha : a ∈ L) (_hb : b ∈ L) (h : cycNext L a = b) :
    (a < b → ∀ c ∈ L, ¬(a < c ∧ c < b)) ∧ (b ≤ a → ∀ c ∈ L, b ≤ c ∧ c ≤ a) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hnext := cycNext_getElem hL i hi
  rw [h] at hnext
  have hpw := List.pairwise_iff_getElem.mp hsort
  by_cases hi1 : i + 1 = L.length
  · have hidx : (i + 1) % L.length = 0 := by rw [hi1, Nat.mod_self]
    simp only [hidx] at hnext
    have hba : b ≤ L[i] := by
      rw [hnext]
      by_cases hi0 : i = 0
      · subst hi0; exact le_rfl
      · exact hpw 0 i (by omega) hi (by omega)
    refine ⟨fun hab ↦ (Nat.not_lt.mpr hba hab).elim, fun _ c hc ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    constructor
    · rw [hnext]
      by_cases hk0 : k = 0
      · subst hk0; exact le_rfl
      · exact hpw 0 k (by omega) hk (by omega)
    · by_cases hki : k = i
      · subst hki; exact le_rfl
      · exact hpw k i hk hi (by omega)
  · have hidx : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hidx] at hnext
    have hab : L[i] ≤ b := by rw [hnext]; exact hpw i (i + 1) hi (by omega) (by omega)
    have hne : L[i] ≠ b := by
      rw [hnext]; exact fun heq ↦ by
        have := (List.nodup_iff_injective_getElem.mp hL)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨i + 1, by omega⟩) heq
        simp only [Fin.mk.injEq] at this; omega
    have hlt : L[i] < b := lt_of_le_of_ne hab hne
    refine ⟨fun _ c hc ⟨hc1, hc2⟩ ↦ ?_, fun hba ↦ (Nat.not_lt.mpr hba hlt).elim⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk_gt : i < k := by
      by_contra hle; have hle' : k ≤ i := by omega
      have hle_val : L[k] ≤ L[i] := by
        rcases eq_or_lt_of_le hle' with rfl | hlt'
        · exact le_rfl
        · exact hpw k i hk hi hlt'
      omega
    have hk_lt : k < i + 1 := by
      by_contra hle; have hge : i + 1 ≤ k := by omega
      have hge_val : b ≤ L[k] := by
        rw [hnext]
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact le_rfl
        · exact hpw (i + 1) k (by omega) hk hlt'
      omega
    omega

private lemma avoidsSegment_lt_or_gt {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    {b : GaussArrow 1} {i : Fin m} (hb : AvoidsSegment b 0 (seg i).1 (seg i).2) (ih : Bool) :
    endptPos (b, ih) < (seg i).1 ∨ (seg i).2 < endptPos (b, ih) := by
  have hav := (avoidsSegment_iff b 0 (seg i).1 (seg i).2).mp hb
  rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le] at hav
  rw [endptPos_def]
  cases ih
  · exact hav.1 (Subsingleton.elim _ _)
  · exact hav.2 (Subsingleton.elim _ _)

private lemma disjointSegments_lt_or_gt {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    {i j : Fin m} (hij : i ≠ j) :
    (seg i).2 < (seg j).1 ∨ (seg j).2 < (seg i).1 := by
  have h := (disjointSegments_iff (seg i).1 (seg i).2 (seg j).1 (seg j).2).mp (hdisj i j hij)
  rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le,
    min_eq_left (hseg j).le, max_eq_right (hseg j).le] at h
  exact h.2.2

/-- Local position set: crossing endpoints of `Lset` together with all segment endpoints. -/
def locPosSet (Lset : GaussDiagram 1) (m : ℕ) (seg : Fin m → ℕ × ℕ) : Finset ℕ :=
  componentPositions Lset 0 ∪ Finset.univ.image (fun i ↦ (seg i).1) ∪
    Finset.univ.image (fun i ↦ (seg i).2)

/-- Definitional expansion of `locPosSet Lset m seg`. -/
lemma locPosSet_def (Lset : GaussDiagram 1) (m : ℕ) (seg : Fin m → ℕ × ℕ) :
    locPosSet Lset m seg = componentPositions Lset 0 ∪
      Finset.univ.image (fun i ↦ (seg i).1) ∪ Finset.univ.image (fun i ↦ (seg i).2) := by rfl

/-- Position map `(↥Lset × Bool) ⊕ (Fin m × Bool) → ℕ`. -/
def locNodePos {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ) :
    (↥Lset × Bool) ⊕ (Fin m × Bool) → ℕ
  | Sum.inl p => endptPos (p.1.1, p.2)
  | Sum.inr (i, false) => (seg i).1
  | Sum.inr (i, true) => (seg i).2

/-- Position of an interior crossing half-endpoint node `Sum.inl p`. -/
@[simp]
lemma locNodePos_inl {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ) (p : ↥Lset × Bool) :
    locNodePos seg (Sum.inl p) = endptPos (p.1.1, p.2) := by rfl

/-- Position of a segment inlet node `Sum.inr (i, false)`. -/
@[simp]
lemma locNodePos_inr_false {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ) (i : Fin m) :
    locNodePos (Lset := Lset) seg (Sum.inr (i, false)) = (seg i).1 := by rfl

/-- Position of a segment outlet node `Sum.inr (i, true)`. -/
@[simp]
lemma locNodePos_inr_true {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ) (i : Fin m) :
    locNodePos (Lset := Lset) seg (Sum.inr (i, true)) = (seg i).2 := by rfl

/-- Every local tangle node position belongs to `locPosSet Lset m seg`. -/
lemma locNodePos_mem {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (u : (↥Lset × Bool) ⊕ (Fin m × Bool)) :
    locNodePos seg u ∈ locPosSet Lset m seg := by
  rcases u with p | ⟨i, d⟩
  · rw [locNodePos_inl, locPosSet_def]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (endptPos_mem_componentPositions p.1 p.2))
  · cases d
    · rw [locNodePos_inr_false, locPosSet_def]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · rw [locNodePos_inr_true, locPosSet_def]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Under well-formedness, segment containment, and pairwise disjointness, `locNodePos` is
injective. -/
lemma locNodePos_injective {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2) :
    Function.Injective (locNodePos (Lset := Lset) seg) := by
  have seg_disj_pt : ∀ (a : ↥Lset) (ih : Bool) (j : Fin m) (d : Bool),
      endptPos (a.1, ih) ≠ (if d then (seg j).2 else (seg j).1) := by
    intro a ih j d heq
    obtain ⟨i, hi1, hi2⟩ := hinside a.1 a.2 ih
    by_cases hij : i = j
    · subst hij; cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;>
        rw [heq] at hi1 hi2 <;> omega
    · have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
      have hj := hseg j
      cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;>
        rw [heq] at hi1 hi2 <;> omega
  rintro (p₁ | ⟨i₁, d₁⟩) (p₂ | ⟨i₂, d₂⟩) h
  · rw [locNodePos_inl, locNodePos_inl] at h
    have hsub : (posEquiv hL p₁ : ℕ) = posEquiv hL p₂ := by
      rw [posEquiv_coe_apply, posEquiv_coe_apply]; exact h
    exact congrArg Sum.inl ((posEquiv hL).injective (Subtype.ext hsub))
  · exfalso; rw [locNodePos_inl] at h
    cases d₂ <;> [exact seg_disj_pt p₁.1 p₁.2 i₂ false h; exact seg_disj_pt p₁.1 p₁.2 i₂ true h]
  · exfalso; rw [locNodePos_inl] at h
    cases d₁ <;> [exact seg_disj_pt p₂.1 p₂.2 i₁ false h.symm;
      exact seg_disj_pt p₂.1 p₂.2 i₁ true h.symm]
  · by_cases hij : i₁ = i₂
    · subst hij; cases d₁ <;> cases d₂ <;> simp only [locNodePos] at h
      · rfl
      · exact absurd h (ne_of_lt (hseg i₁))
      · exact absurd h (ne_of_gt (hseg i₁))
      · rfl
    · exfalso
      have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
      have h1 := hseg i₁; have h2 := hseg i₂
      cases d₁ <;> cases d₂ <;> simp only [locNodePos] at h <;> omega

private lemma union_seg_card {D : GaussDiagram 1} {m : ℕ} (hD : D.IsWellFormed)
    (seg : Fin m → ℕ × ℕ) (nodePos : (↥D × Bool) ⊕ (Fin m × Bool) → ℕ)
    (h_inl : ∀ p : ↥D × Bool, nodePos (Sum.inl p) = endptPos (p.1.1, p.2))
    (h_inr0 : ∀ i : Fin m, nodePos (Sum.inr (i, false)) = (seg i).1)
    (h_inr1 : ∀ i : Fin m, nodePos (Sum.inr (i, true)) = (seg i).2)
    (hinj : Function.Injective nodePos) :
    (componentPositions D 0 ∪ Finset.univ.image (fun i ↦ (seg i).1) ∪
      Finset.univ.image (fun i ↦ (seg i).2)).card =
      Fintype.card ((↥D × Bool) ⊕ (Fin m × Bool)) := by
  have hdisj_c_lo : Disjoint (componentPositions D 0)
      (Finset.univ.image fun i : Fin m ↦ (seg i).1) :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      let p := (posEquiv hD).symm ⟨_, hx⟩
      have hp := endptPos_posEquiv_symm hD ⟨_, hx⟩
      have heq := hinj (a₁ := Sum.inl p) (a₂ := Sum.inr (j, false))
        (by rw [h_inl, h_inr0]; exact hp)
      cases heq
  have hdisj_cl_hi : Disjoint (componentPositions D 0 ∪
      Finset.univ.image fun i : Fin m ↦ (seg i).1)
      (Finset.univ.image fun i : Fin m ↦ (seg i).2) :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · let p := (posEquiv hD).symm ⟨_, hx⟩
        have hp := endptPos_posEquiv_symm hD ⟨_, hx⟩
        have heq := hinj (a₁ := Sum.inl p) (a₂ := Sum.inr (j, true))
          (by rw [h_inl, h_inr1]; exact hp)
        cases heq
      · rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
        have heq := hinj (a₁ := Sum.inr (i, false)) (a₂ := Sum.inr (j, true))
          (by rw [h_inr0, h_inr1]; exact hi)
        cases heq
  have hinj1 : Function.Injective (fun i : Fin m ↦ (seg i).1) := fun i j h ↦
    congrArg Prod.fst (Sum.inr.inj (hinj (a₁ := Sum.inr (i, false)) (a₂ := Sum.inr (j, false))
      (by rw [h_inr0, h_inr0]; exact h)))
  have hinj2 : Function.Injective (fun i : Fin m ↦ (seg i).2) := fun i j h ↦
    congrArg Prod.fst (Sum.inr.inj (hinj (a₁ := Sum.inr (i, true)) (a₂ := Sum.inr (j, true))
      (by rw [h_inr1, h_inr1]; exact h)))
  have hcard : (componentPositions D 0).card = Fintype.card (↥D × Bool) := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (posEquiv hD).symm
  rw [Finset.card_union_of_disjoint hdisj_cl_hi, Finset.card_union_of_disjoint hdisj_c_lo,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_univ, Fintype.card_fin, hcard,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_coe]
  ring

/-- Bijection `(↥Lset × Bool) ⊕ (Fin m × Bool) ≃ ↥(locPosSet Lset m seg)`. -/
noncomputable def locPosEquiv {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2) :
    ((↥Lset × Bool) ⊕ (Fin m × Bool)) ≃ ↥(locPosSet Lset m seg) :=
  Equiv.ofBijective
    (fun u ↦ ⟨locNodePos seg u, locNodePos_mem seg u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun _ _ h ↦ locNodePos_injective seg hL hseg hdisj hinside (congrArg Subtype.val h),
      by
        rw [Fintype.card_coe, locPosSet_def]
        exact (union_seg_card hL seg (locNodePos seg)
          (locNodePos_inl seg) (locNodePos_inr_false seg) (locNodePos_inr_true seg)
          (locNodePos_injective seg hL hseg hdisj hinside)).symm⟩)

private lemma locPosEquiv_coe {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (u : (↥Lset × Bool) ⊕ (Fin m × Bool)) :
    ((locPosEquiv seg hL hseg hdisj hinside u) : ℕ) = locNodePos seg u := by
  unfold locPosEquiv; rfl

/-- Evaluating `locNodePos` on the inverse image of `q` under `locPosEquiv` recovers `q.1`. -/
lemma locNodePos_symm {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (q : ↥(locPosSet Lset m seg)) :
    locNodePos seg ((locPosEquiv seg hL hseg hdisj hinside).symm q) = q.1 := by
  rw [← locPosEquiv_coe seg hL hseg hdisj hinside]
  exact congrArg Subtype.val ((locPosEquiv seg hL hseg hdisj hinside).apply_symm_apply q)

/-- Characterization of `(locPosEquiv ...).symm q = u` in terms of `locNodePos`. -/
lemma locPosEquiv_symm_eq_iff {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (q : ↥(locPosSet Lset m seg)) (u : (↥Lset × Bool) ⊕ (Fin m × Bool)) :
    (locPosEquiv seg hL hseg hdisj hinside).symm q = u ↔ locNodePos seg u = q.1 := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, locPosEquiv_coe, eq_comm]

private noncomputable def locStep {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2) :
    Equiv.Perm (((↥Lset × Bool) ⊕ (Fin m × Bool)) × Bool) where
  toFun z :=
    let L := (locPosSet Lset m seg).sort (· ≤ ·)
    let p := locNodePos seg z.1
    if z.2 then
      ((locPosEquiv seg hL hseg hdisj hinside).symm ⟨cycNext L p,
        (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (locNodePos_mem seg z.1)))⟩, false)
    else
      ((locPosEquiv seg hL hseg hdisj hinside).symm ⟨cycPrev L p,
        (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (locNodePos_mem seg z.1)))⟩, true)
  invFun z :=
    let L := (locPosSet Lset m seg).sort (· ≤ ·)
    let p := locNodePos seg z.1
    if z.2 then
      ((locPosEquiv seg hL hseg hdisj hinside).symm ⟨cycNext L p,
        (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (locNodePos_mem seg z.1)))⟩, false)
    else
      ((locPosEquiv seg hL hseg hdisj hinside).symm ⟨cycPrev L p,
        (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (locNodePos_mem seg z.1)))⟩, true)
  left_inv z := by
    rcases z with ⟨u, d⟩
    let L := (locPosSet Lset m seg).sort (· ≤ ·)
    let e := locPosEquiv seg hL hseg hdisj hinside
    have hnd := (locPosSet Lset m seg).sort_nodup (· ≤ ·)
    have hu : locNodePos seg u ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg u)
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine Prod.ext (e.injective (Subtype.ext ?_)) rfl
      dsimp only [e]; rw [locPosEquiv_coe, locPosEquiv_coe, locNodePos_symm]
      dsimp only; rw [locNodePos_symm]; exact cycNext_cycPrev hnd hu
    · refine Prod.ext (e.injective (Subtype.ext ?_)) rfl
      dsimp only [e]; rw [locPosEquiv_coe, locPosEquiv_coe, locNodePos_symm]
      dsimp only; rw [locNodePos_symm]; exact cycPrev_cycNext hnd hu
  right_inv z := by
    rcases z with ⟨u, d⟩
    let L := (locPosSet Lset m seg).sort (· ≤ ·)
    let e := locPosEquiv seg hL hseg hdisj hinside
    have hnd := (locPosSet Lset m seg).sort_nodup (· ≤ ·)
    have hu : locNodePos seg u ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg u)
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine Prod.ext (e.injective (Subtype.ext ?_)) rfl
      dsimp only [e]; rw [locPosEquiv_coe, locPosEquiv_coe, locNodePos_symm]
      dsimp only; rw [locNodePos_symm]; exact cycNext_cycPrev hnd hu
    · refine Prod.ext (e.injective (Subtype.ext ?_)) rfl
      dsimp only [e]; rw [locPosEquiv_coe, locPosEquiv_coe, locNodePos_symm]
      dsimp only; rw [locNodePos_symm]; exact cycPrev_cycNext hnd hu

private lemma locStep_involutive {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (z : ((↥Lset × Bool) ⊕ (Fin m × Bool)) × Bool) :
    locStep seg hL hseg hdisj hinside (locStep seg hL hseg hdisj hinside z) = z := by
  change (locStep seg hL hseg hdisj hinside).invFun
    ((locStep seg hL hseg hdisj hinside).toFun z) = z
  exact (locStep seg hL hseg hdisj hinside).left_inv z

private def locIn {Lset : GaussDiagram 1} {m : ℕ} :
    (↥Lset × Bool × Bool) ⊕ (Fin m × Bool) → ((↥Lset × Bool) ⊕ (Fin m × Bool)) × Bool
  | Sum.inl (a, ih, d) => (Sum.inl (a, ih), d)
  | Sum.inr (i, d) => (Sum.inr (i, d), !d)

private def isLocNode {Lset : GaussDiagram 1} {m : ℕ} :
    ((↥Lset × Bool) ⊕ (Fin m × Bool)) × Bool → Bool
  | (Sum.inl _, _) => true
  | (Sum.inr (_, d₁), d₂) => d₁ != d₂

private def locOut {Lset : GaussDiagram 1} {m : ℕ} :
    ((↥Lset × Bool) ⊕ (Fin m × Bool)) × Bool → (↥Lset × Bool × Bool) ⊕ (Fin m × Bool)
  | (Sum.inl (a, ih), d) => Sum.inl (a, ih, d)
  | (Sum.inr (i, d), _) => Sum.inr (i, d)

private lemma locStep_isLocNode_false {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (z : ((↥Lset × Bool) ⊕ (Fin m × Bool)) × Bool) (hz : isLocNode z = false) :
    isLocNode (locStep seg hL hseg hdisj hinside z) = false := by
  let L := (locPosSet Lset m seg).sort (· ≤ ·)
  let e := locPosEquiv seg hL hseg hdisj hinside
  have hsort := (locPosSet Lset m seg).pairwise_sort (· ≤ ·)
  have hnd := (locPosSet Lset m seg).sort_nodup (· ≤ ·)
  have hhi_mem : ∀ j : Fin m, (seg j).2 ∈ L := fun j ↦
    (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg (Sum.inr (j, true)))
  have hlo_mem : ∀ j : Fin m, (seg j).1 ∈ L := fun j ↦
    (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg (Sum.inr (j, false)))
  rcases z with ⟨p | ⟨i, d₁⟩, d₂⟩
  · simp [isLocNode] at hz
  · have hne : d₁ = d₂ := by simpa [isLocNode] using hz
    subst hne
    cases d₁
    · have ha : (seg i).1 ∈ L := hlo_mem i
      have hnb := cycPrev_no_lt hsort hnd (cycPrev_mem ha) ha rfl
      have h_no_in_seg : ∀ k : Fin m, (seg k).1 < cycPrev L (seg i).1 →
          cycPrev L (seg i).1 < (seg k).2 → False := fun k hk1 hk2 ↦ by
        by_cases hlt : cycPrev L (seg i).1 < (seg i).1
        · by_cases hk2_lt : (seg k).2 < (seg i).1
          · exact hnb.1 hlt (seg k).2 (hhi_mem k) ⟨hk2, hk2_lt⟩
          · have hik : i ≠ k := fun h ↦ by subst h; omega
            have hdj := disjointSegments_lt_or_gt seg hseg hdisj hik
            have hi := hseg i; have hk := hseg k; omega
        · have hle := hnb.2 (Nat.le_of_not_lt hlt) (seg k).2 (hhi_mem k)
          dsimp only [L] at hk1 hk2 hle; omega
      rcases hq : e.symm ⟨cycPrev L (seg i).1, (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ha)⟩ with
          p' | ⟨j, dj⟩
      · exfalso
        have hp' : endptPos (p'.1.1, p'.2) = cycPrev L (seg i).1 := by
          have h := (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ _).mp hq
          dsimp only at h; rw [locNodePos_inl] at h; exact h
        obtain ⟨k, hk1, hk2⟩ := hinside p'.1.1 p'.1.2 p'.2
        rw [hp'] at hk1 hk2; exact h_no_in_seg k hk1 hk2
      · cases dj
        · exfalso
          have hj : (seg j).1 = cycPrev L (seg i).1 := by
            have h := (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ _).mp hq
            dsimp only at h; rw [locNodePos_inr_false] at h; exact h
          have hk := hseg j; rw [hj] at hk
          by_cases hlt : cycPrev L (seg i).1 < (seg i).1
          · by_cases hj2_lt : (seg j).2 < (seg i).1
            · exact hnb.1 hlt (seg j).2 (hhi_mem j) ⟨hk, hj2_lt⟩
            · have hij : i ≠ j := fun h ↦ by subst h; omega
              have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
              have hi := hseg i; have hjj := hseg j; omega
          · have hle := hnb.2 (Nat.le_of_not_lt hlt) (seg j).2 (hhi_mem j)
            dsimp only [L] at hk hle; omega
        · change isLocNode (e.symm ⟨cycPrev L (seg i).1, _⟩, true) = false
          rw [hq]; rfl
    · have hb : (seg i).2 ∈ L := hhi_mem i
      have hnb := cycNext_no_lt hsort hnd hb (cycNext_mem hb) rfl
      have h_no_in_seg : ∀ k : Fin m, (seg k).1 < cycNext L (seg i).2 →
          cycNext L (seg i).2 < (seg k).2 → False := fun k hk1 hk2 ↦ by
        by_cases hlt : (seg i).2 < cycNext L (seg i).2
        · by_cases hk1_gt : (seg i).2 < (seg k).1
          · exact hnb.1 hlt (seg k).1 (hlo_mem k) ⟨hk1_gt, hk1⟩
          · have hik : i ≠ k := fun h ↦ by subst h; omega
            have hdj := disjointSegments_lt_or_gt seg hseg hdisj hik
            have hi := hseg i; have hk := hseg k; omega
        · have hle := (hnb.2 (Nat.le_of_not_lt hlt) (seg k).1 (hlo_mem k)).1
          dsimp only [L] at hk1 hk2 hle; omega
      rcases hq : e.symm ⟨cycNext L (seg i).2, (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem hb)⟩ with
          p' | ⟨j, dj⟩
      · exfalso
        have hp' : endptPos (p'.1.1, p'.2) = cycNext L (seg i).2 := by
          have h := (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ _).mp hq
          dsimp only at h; rw [locNodePos_inl] at h; exact h
        obtain ⟨k, hk1, hk2⟩ := hinside p'.1.1 p'.1.2 p'.2
        rw [hp'] at hk1 hk2; exact h_no_in_seg k hk1 hk2
      · cases dj
        · change isLocNode (e.symm ⟨cycNext L (seg i).2, _⟩, false) = false
          rw [hq]; rfl
        · exfalso
          have hj : (seg j).2 = cycNext L (seg i).2 := by
            have h := (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ _).mp hq
            dsimp only at h; rw [locNodePos_inr_true] at h; exact h
          have hk := hseg j; rw [hj] at hk
          by_cases hlt : (seg i).2 < cycNext L (seg i).2
          · by_cases hj1_gt : (seg i).2 < (seg j).1
            · exact hnb.1 hlt (seg j).1 (hlo_mem j) ⟨hj1_gt, hk⟩
            · have hij : i ≠ j := fun h ↦ by subst h; omega
              have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
              have hi := hseg i; have hjj := hseg j; omega
          · have hle := (hnb.2 (Nat.le_of_not_lt hlt) (seg j).1 (hlo_mem j)).1
            dsimp only [L] at hk hle; omega

private lemma locStep_isLocNode_true {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (z : ((↥Lset × Bool) ⊕ (Fin m × Bool)) × Bool) (hz : isLocNode z = true) :
    isLocNode (locStep seg hL hseg hdisj hinside z) = true := by
  by_contra hfalse
  have hf : isLocNode (locStep seg hL hseg hdisj hinside z) = false := by
    cases h : isLocNode (locStep seg hL hseg hdisj hinside z) <;> simp_all
  have hf2 := locStep_isLocNode_false seg hL hseg hdisj hinside _ hf
  rw [locStep_involutive seg hL hseg hdisj hinside z, hz] at hf2
  cases hf2

private lemma locIn_locOut {Lset : GaussDiagram 1} {m : ℕ}
    {z : ((↥Lset × Bool) ⊕ (Fin m × Bool)) × Bool} (hz : isLocNode z = true) :
    locIn (locOut z) = z := by
  rcases z with ⟨⟨a, ih⟩ | ⟨i, d₁⟩, d₂⟩
  · rfl
  · simp only [isLocNode, bne_iff_ne, ne_eq] at hz
    cases d₁ <;> cases d₂ <;> simp_all [locIn, locOut]

private lemma locOut_locIn {Lset : GaussDiagram 1} {m : ℕ}
    (v : (↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) :
    locOut (locIn v) = v := by
  rcases v with ⟨a, ih, d⟩ | ⟨i, d⟩ <;> rfl

private lemma isLocNode_locIn {Lset : GaussDiagram 1} {m : ℕ}
    (v : (↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) :
    isLocNode (locIn v) = true := by
  rcases v with ⟨a, ih, d⟩ | ⟨i, d⟩ <;> simp [locIn, isLocNode]

/-- Local tangle arc involution `β_loc` on `(↥Lset × Bool × Bool) ⊕ (Fin m × Bool)`. -/
noncomputable def locBeta {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2) :
    Equiv.Perm ((↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) where
  toFun v := locOut (locStep seg hL hseg hdisj hinside (locIn v))
  invFun v := locOut (locStep seg hL hseg hdisj hinside (locIn v))
  left_inv v := by
    dsimp only
    have hz := locStep_isLocNode_true seg hL hseg hdisj hinside _ (isLocNode_locIn v)
    rw [locIn_locOut hz, locStep_involutive, locOut_locIn]
  right_inv v := by
    dsimp only
    have hz := locStep_isLocNode_true seg hL hseg hdisj hinside _ (isLocNode_locIn v)
    rw [locIn_locOut hz, locStep_involutive, locOut_locIn]

/-- `locBeta` is an involution. -/
lemma locBeta_involutive {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (v : (↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) :
    locBeta seg hL hseg hdisj hinside (locBeta seg hL hseg hdisj hinside v) = v := by
  change (locBeta seg hL hseg hdisj hinside).invFun
    ((locBeta seg hL hseg hdisj hinside).toFun v) = v
  exact (locBeta seg hL hseg hdisj hinside).left_inv v

/-- Branch formula for `locBeta` on an interior crossing half-endpoint node `Sum.inl (a, ih, d)`. -/
lemma locBeta_inl {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (a : ↥Lset) (ih d : Bool) :
    let L := (locPosSet Lset m seg).sort (· ≤ ·)
    let p := endptPos (a.1, ih)
    let tgt := if d then cycNext L p else cycPrev L p
    let htgt : tgt ∈ L := by
      have hp : p ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg (Sum.inl (a, ih)))
      cases d <;> [exact cycPrev_mem hp; exact cycNext_mem hp]
    locBeta seg hL hseg hdisj hinside (Sum.inl (a, ih, d)) =
      match (locPosEquiv seg hL hseg hdisj hinside).symm
          ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ with
      | Sum.inl p' => Sum.inl (p'.1, p'.2, !d)
      | Sum.inr b => Sum.inr b := by
  intro L p tgt htgt
  have hin : locIn (locBeta seg hL hseg hdisj hinside (Sum.inl (a, ih, d))) =
      locStep seg hL hseg hdisj hinside (locIn (Sum.inl (a, ih, d))) :=
    locIn_locOut (locStep_isLocNode_true seg hL hseg hdisj hinside _
      (isLocNode_locIn (Sum.inl (a, ih, d))))
  have hst : locStep seg hL hseg hdisj hinside (locIn (Sum.inl (a, ih, d))) =
      ((locPosEquiv seg hL hseg hdisj hinside).symm ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩,
        !d) := by
    cases d <;> rfl
  rw [hst] at hin
  have := congrArg locOut hin
  rw [locOut_locIn] at this
  cases hq : (locPosEquiv seg hL hseg hdisj hinside).symm
      ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ <;> rw [hq] at this <;> exact this

/-- Branch formula for `locBeta` on a boundary segment node `Sum.inr (i, d)`. -/
lemma locBeta_inr {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (i : Fin m) (d : Bool) :
    let L := (locPosSet Lset m seg).sort (· ≤ ·)
    let tgt := if d then cycPrev L (seg i).2 else cycNext L (seg i).1
    let htgt : tgt ∈ L := by
      have hp : locNodePos (Lset := Lset) seg (Sum.inr (i, d)) ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg (Sum.inr (i, d)))
      cases d <;> [exact cycNext_mem hp; exact cycPrev_mem hp]
    locBeta seg hL hseg hdisj hinside (Sum.inr (i, d)) =
      match (locPosEquiv seg hL hseg hdisj hinside).symm
          ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ with
      | Sum.inl p' => Sum.inl (p'.1, p'.2, d)
      | Sum.inr b => Sum.inr b := by
  intro L tgt htgt
  have hin : locIn (locBeta seg hL hseg hdisj hinside (Sum.inr (i, d))) =
      locStep seg hL hseg hdisj hinside (locIn (Sum.inr (i, d))) :=
    locIn_locOut (locStep_isLocNode_true seg hL hseg hdisj hinside _
      (isLocNode_locIn (Sum.inr (i, d))))
  have hst : locStep seg hL hseg hdisj hinside (locIn (Sum.inr (i, d))) =
      ((locPosEquiv seg hL hseg hdisj hinside).symm ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩,
        d) := by
    cases d <;> rfl
  rw [hst] at hin
  have := congrArg locOut hin
  rw [locOut_locIn] at this
  cases hq : (locPosEquiv seg hL hseg hdisj hinside).symm
      ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ <;> rw [hq] at this <;> exact this

/-- Local tangle smoothing involution `α_loc` on `((↥Lset × Bool × Bool) ⊕ B) ⊕ B`. -/
def localAlpha (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool) :
    Equiv.Perm (((↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) ⊕ (Fin m × Bool)) :=
  extAlpha Lset m σ

/-- Evaluation of `localAlpha` on an interior crossing node `Sum.inl (Sum.inl v)`. -/
@[simp]
lemma localAlpha_inl_inl (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool)
    (v : ↥Lset × Bool × Bool) :
    localAlpha Lset m σ (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inl (diagramAlpha Lset σ v)) :=
  extAlpha_inl_inl Lset m σ v

/-- Evaluation of `localAlpha` on an inner boundary node `Sum.inl (Sum.inr b)`. -/
@[simp]
lemma localAlpha_inl_inr (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool) (b : Fin m × Bool) :
    localAlpha Lset m σ (Sum.inl (Sum.inr b)) = Sum.inr b :=
  extAlpha_inl_inr Lset m σ b

/-- Evaluation of `localAlpha` on an outer boundary node `Sum.inr b`. -/
@[simp]
lemma localAlpha_inr (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool) (b : Fin m × Bool) :
    localAlpha Lset m σ (Sum.inr b) = Sum.inl (Sum.inr b) :=
  extAlpha_inr Lset m σ b

/-- `localAlpha` is an involution. -/
lemma localAlpha_involutive (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool)
    (z : ((↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) ⊕ (Fin m × Bool)) :
    localAlpha Lset m σ (localAlpha Lset m σ z) = z :=
  extAlpha_involutive Lset m σ z

/-- Local tangle vertex weight on `(↥Lset × Bool × Bool) ⊕ (Fin m × Bool)`. -/
def localWeight (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool) :
    (↥Lset × Bool × Bool) ⊕ (Fin m × Bool) → ℤ :=
  extWeight Lset m σ

/-- Weight of `localWeight` on an interior crossing node `Sum.inl v`. -/
@[simp]
lemma localWeight_inl (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool) (v : ↥Lset × Bool × Bool) :
    localWeight Lset m σ (Sum.inl v) = diagramWeight Lset σ v :=
  extWeight_inl Lset m σ v

/-- Weight of `localWeight` on a boundary segment node `Sum.inr b`. -/
@[simp]
lemma localWeight_inr (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool) (b : Fin m × Bool) :
    localWeight Lset m σ (Sum.inr b) = 0 :=
  extWeight_inr Lset m σ b

/-- `localWeight` is antisymmetric under `localAlpha` on `(↥Lset × Bool × Bool) ⊕ B ⊕ B`. -/
lemma localWeight_anti (Lset : GaussDiagram 1) (m : ℕ) (σ : Lset → Bool)
    (z : ((↥Lset × Bool × Bool) ⊕ (Fin m × Bool)) ⊕ (Fin m × Bool)) :
    Sum.elim (localWeight Lset m σ) (0 : Fin m × Bool → ℤ) (localAlpha Lset m σ z) =
      -Sum.elim (localWeight Lset m σ) (0 : Fin m × Bool → ℤ) z := by
  rcases z with ((v | b) | b)
  · dsimp only [Sum.elim_inl]
    rw [localAlpha_inl_inl, Sum.elim_inl, localWeight_inl, localWeight_inl]
    exact diagramWeight_alpha Lset σ v
  · simp [localWeight, localAlpha]
  · simp [localWeight, localAlpha]

/-- Explicit `locBeta` pairings on a segment containing exactly two ordered crossing endpoints. -/
lemma locBeta_two_pts_seg {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hL : Lset.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (i : Fin m) (u₁ u₂ : ↥Lset × Bool)
    (h1 : (seg i).1 < endptPos (u₁.1.1, u₁.2))
    (h12 : endptPos (u₁.1.1, u₁.2) < endptPos (u₂.1.1, u₂.2))
    (h2 : endptPos (u₂.1.1, u₂.2) < (seg i).2)
    (honly : ∀ p : ↥Lset × Bool, (seg i).1 < endptPos (p.1.1, p.2) →
      endptPos (p.1.1, p.2) < (seg i).2 → p = u₁ ∨ p = u₂) :
    let β := locBeta seg hL hseg hdisj hinside
    β (Sum.inr (i, false)) = Sum.inl (u₁.1, u₁.2, false) ∧
    β (Sum.inl (u₁.1, u₁.2, true)) = Sum.inl (u₂.1, u₂.2, false) ∧
    β (Sum.inl (u₂.1, u₂.2, true)) = Sum.inr (i, true) ∧
    β (Sum.inr (i, true)) = Sum.inl (u₂.1, u₂.2, true) ∧
    β (Sum.inl (u₂.1, u₂.2, false)) = Sum.inl (u₁.1, u₁.2, true) ∧
    β (Sum.inl (u₁.1, u₁.2, false)) = Sum.inr (i, false) := by
  let L := (locPosSet Lset m seg).sort (· ≤ ·)
  let e := locPosEquiv seg hL hseg hdisj hinside
  have hsort := (locPosSet Lset m seg).pairwise_sort (· ≤ ·)
  have hnd := (locPosSet Lset m seg).sort_nodup (· ≤ ·)
  have hlo : (seg i).1 ∈ L :=
    (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg (Sum.inr (i, false)))
  have hhi : (seg i).2 ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg (Sum.inr (i, true)))
  have hu1 : endptPos (u₁.1.1, u₁.2) ∈ L :=
    (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg (Sum.inl u₁))
  have hu2 : endptPos (u₂.1.1, u₂.2) ∈ L :=
    (Finset.mem_sort (· ≤ ·)).mpr (locNodePos_mem seg (Sum.inl u₂))
  have hno_seg : ∀ x ∈ L, (seg i).1 < x → x < (seg i).2 →
      x = endptPos (u₁.1.1, u₁.2) ∨ x = endptPos (u₂.1.1, u₂.2) := by
    intro x hx hx1 hx2
    rw [Finset.mem_sort] at hx
    rcases hq : e.symm ⟨x, hx⟩ with p | ⟨j, d⟩
    · have hp : endptPos (p.1.1, p.2) = x := by
        have h := (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ _).mp hq
        dsimp only at h; rw [locNodePos_inl] at h; exact h
      rw [← hp] at hx1 hx2 ⊢
      rcases honly p hx1 hx2 with rfl | rfl <;> [left; right] <;> rfl
    · exfalso
      have hj : locNodePos seg (Sum.inr (j, d)) = x :=
        (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ _).mp hq
      by_cases hij : i = j
      · subst hij; cases d <;> simp only [locNodePos] at hj <;> omega
      · have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
        have hi := hseg i; have hjj := hseg j
        cases d <;> simp only [locNodePos] at hj <;> omega
  have hc1 : cycNext L (seg i).1 = endptPos (u₁.1.1, u₁.2) :=
    cycNext_eq_of_no_between hsort hnd hlo hu1 h1 fun x hx ⟨hx1, hx2⟩ ↦ by
      rcases hno_seg x hx hx1 (by omega) with rfl | rfl <;> omega
  have hc2 : cycNext L (endptPos (u₁.1.1, u₁.2)) = endptPos (u₂.1.1, u₂.2) :=
    cycNext_eq_of_no_between hsort hnd hu1 hu2 h12 fun x hx ⟨hx1, hx2⟩ ↦ by
      rcases hno_seg x hx (by omega) (by omega) with rfl | rfl <;> omega
  have hc3 : cycNext L (endptPos (u₂.1.1, u₂.2)) = (seg i).2 :=
    cycNext_eq_of_no_between hsort hnd hu2 hhi h2 fun x hx ⟨hx1, hx2⟩ ↦ by
      rcases hno_seg x hx (by omega) hx2 with rfl | rfl <;> omega
  have hp3 : cycPrev L (seg i).2 = endptPos (u₂.1.1, u₂.2) := by
    rw [← hc3, cycPrev_cycNext hnd hu2]
  have hp2 : cycPrev L (endptPos (u₂.1.1, u₂.2)) = endptPos (u₁.1.1, u₁.2) := by
    rw [← hc2, cycPrev_cycNext hnd hu1]
  have hp1 : cycPrev L (endptPos (u₁.1.1, u₁.2)) = (seg i).1 := by
    rw [← hc1, cycPrev_cycNext hnd hlo]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := locBeta_inr seg hL hseg hdisj hinside i false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h, (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ (Sum.inl u₁)).mpr
      (by dsimp only [L]; rw [locNodePos_inl, hc1])]
  · have h := locBeta_inl seg hL hseg hdisj hinside u₁.1 u₁.2 true
    simp only [↓reduceIte] at h
    rw [h, (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ (Sum.inl u₂)).mpr
      (by dsimp only [L]; rw [locNodePos_inl, hc2])]; rfl
  · have h := locBeta_inl seg hL hseg hdisj hinside u₂.1 u₂.2 true
    simp only [↓reduceIte] at h
    rw [h, (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ (Sum.inr (i, true))).mpr
      (by dsimp only [L]; rw [locNodePos_inr_true, hc3])]
  · have h := locBeta_inr seg hL hseg hdisj hinside i true
    simp only [↓reduceIte] at h
    rw [h, (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ (Sum.inl u₂)).mpr
      (by dsimp only [L]; rw [locNodePos_inl, hp3])]
  · have h := locBeta_inl seg hL hseg hdisj hinside u₂.1 u₂.2 false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h, (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ (Sum.inl u₁)).mpr
      (by dsimp only [L]; rw [locNodePos_inl, hp2])]; rfl
  · have h := locBeta_inl seg hL hseg hdisj hinside u₁.1 u₁.2 false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h, (locPosEquiv_symm_eq_iff seg hL hseg hdisj hinside _ (Sum.inr (i, false))).mpr
      (by dsimp only [L]; rw [locNodePos_inr_false, hp1])]

end LocalTangle

/-! ### Part 2: Union Diagram Positions and Cyclic-Order Bridge -/

section UnionPositionBridge

/-- A local diagram strictly inside `seg` is disjoint from an exterior diagram avoiding `seg`. -/
lemma disjoint_of_inside_avoids {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2) :
    Disjoint Lset D₀ := Finset.disjoint_left.mpr fun a haL haD ↦ by
  obtain ⟨i, hi1, hi2⟩ := hinside a haL false
  have h := avoidsSegment_lt_or_gt seg hseg (hav a haD i) false
  omega

/-- Under well-formedness, avoidance, containment, and segment disjointness, `extNodePos` is
injective on `Lset ∪ D₀`. -/
lemma allNodePos_injective {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD : (Lset ∪ D₀).IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2) :
    Function.Injective (extNodePos (D₀ := Lset ∪ D₀) seg) := by
  have seg_pt : ∀ (a : ↥(Lset ∪ D₀)) (ih : Bool) (j : Fin m) (d : Bool),
      endptPos (a.1, ih) ≠ (if d then (seg j).2 else (seg j).1) := by
    intro a ih j d heq
    rcases Finset.mem_union.mp a.2 with haL | haD
    · obtain ⟨i, hi1, hi2⟩ := hinside a.1 haL ih
      by_cases hij : i = j
      · subst hij; cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;>
          rw [heq] at hi1 hi2 <;> omega
      · have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
        have hj := hseg j
        cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;>
          rw [heq] at hi1 hi2 <;> omega
    · have h := avoidsSegment_lt_or_gt seg hseg (hav a.1 haD j) ih
      have hj := hseg j
      cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> omega
  rintro (p₁ | ⟨i₁, d₁⟩) (p₂ | ⟨i₂, d₂⟩) h
  · rw [extNodePos_inl, extNodePos_inl] at h
    have hsub : (posEquiv hD p₁ : ℕ) = posEquiv hD p₂ := by
      rw [posEquiv_coe_apply, posEquiv_coe_apply]; exact h
    exact congrArg Sum.inl ((posEquiv hD).injective (Subtype.ext hsub))
  · exfalso; rw [extNodePos_inl] at h
    cases d₂
    · rw [extNodePos_inr_false] at h; exact seg_pt p₁.1 p₁.2 i₂ false h
    · rw [extNodePos_inr_true] at h; exact seg_pt p₁.1 p₁.2 i₂ true h
  · exfalso; rw [extNodePos_inl] at h
    cases d₁
    · rw [extNodePos_inr_false] at h; exact seg_pt p₂.1 p₂.2 i₁ false h.symm
    · rw [extNodePos_inr_true] at h; exact seg_pt p₂.1 p₂.2 i₁ true h.symm
  · by_cases hij : i₁ = i₂
    · subst hij
      cases d₁ <;> cases d₂ <;> simp only [extNodePos_inr_false, extNodePos_inr_true] at h
      · rfl
      · exact absurd h (ne_of_lt (hseg i₁))
      · exact absurd h (ne_of_gt (hseg i₁))
      · rfl
    · exfalso
      have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
      have h1 := hseg i₁; have h2 := hseg i₂
      cases d₁ <;> cases d₂ <;> simp only [extNodePos_inr_false, extNodePos_inr_true] at h <;> omega

/-- Canonical bijection between union crossing/segment ports and the combined position set. -/
noncomputable def allPosEquiv {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD : (Lset ∪ D₀).IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2) :
    ((↥(Lset ∪ D₀) × Bool) ⊕ (Fin m × Bool)) ≃ ↥(extPosSet (Lset ∪ D₀) m seg) :=
  Equiv.ofBijective
    (fun u ↦ ⟨extNodePos seg u, extNodePos_mem seg u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun _ _ h ↦ allNodePos_injective seg hD hseg hdisj hav hinside (congrArg Subtype.val h),
      by
        rw [Fintype.card_coe, extPosSet_def]
        exact (union_seg_card hD seg (extNodePos seg)
          (extNodePos_inl seg) (extNodePos_inr_false seg) (extNodePos_inr_true seg)
          (allNodePos_injective seg hD hseg hdisj hav hinside)).symm⟩)

/-- Coercion of `allPosEquiv ... u` to `ℕ` equals `extNodePos seg u`. -/
lemma allPosEquiv_coe {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD : (Lset ∪ D₀).IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (u : (↥(Lset ∪ D₀) × Bool) ⊕ (Fin m × Bool)) :
    ((allPosEquiv seg hD hseg hdisj hav hinside u) : ℕ) = extNodePos seg u := by
  unfold allPosEquiv; rfl

/-- Characterization of `(allPosEquiv ...).symm q = u` in terms of `extNodePos`. -/
lemma allPosEquiv_symm_eq_iff {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD : (Lset ∪ D₀).IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    (q : ↥(extPosSet (Lset ∪ D₀) m seg)) (u : (↥(Lset ∪ D₀) × Bool) ⊕ (Fin m × Bool)) :
    (allPosEquiv seg hD hseg hdisj hav hinside).symm q = u ↔ extNodePos seg u = q.1 := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, allPosEquiv_coe, eq_comm]

/-- Circle positions of `Lset ∪ D₀` equal the union of positions of `Lset` and `D₀`. -/
lemma compPos_union (Lset D₀ : GaussDiagram 1) :
    componentPositions (Lset ∪ D₀) 0 = componentPositions Lset 0 ∪ componentPositions D₀ 0 := by
  ext x
  simp only [mem_componentPositions, Finset.mem_union]
  constructor
  · rintro (⟨a, haL | haD, h1, h2⟩ | ⟨a, haL | haD, h1, h2⟩)
    · exact Or.inl (Or.inl ⟨a, haL, h1, h2⟩)
    · exact Or.inr (Or.inl ⟨a, haD, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨a, haL, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨a, haD, h1, h2⟩)
  · rintro ((⟨a, ha, h1, h2⟩ | ⟨a, ha, h1, h2⟩) | (⟨a, ha, h1, h2⟩ | ⟨a, ha, h1, h2⟩))
    · exact Or.inl ⟨a, Or.inl ha, h1, h2⟩
    · exact Or.inr ⟨a, Or.inl ha, h1, h2⟩
    · exact Or.inl ⟨a, Or.inr ha, h1, h2⟩
    · exact Or.inr ⟨a, Or.inr ha, h1, h2⟩

/-- When `cycNext L x` satisfies `P`, it agrees with `cycNext (L.filter P) x`. -/
lemma cycNext_eq_filter_of_mem {L : List ℕ} (hL : L.Nodup) (P : ℕ → Bool)
    {x : ℕ} (hx : x ∈ L) (hPx : P x = true) (hnext : P (cycNext L x) = true) :
    cycNext L x = cycNext (L.filter P) x := by
  obtain ⟨k, _, hkbad, hkhit⟩ := cycNext_filter_reach hL P hx hPx
  have hk_eq : k = 1 := by
    by_contra hne
    have := hkbad 1 le_rfl (by omega)
    rw [Function.iterate_one, hnext] at this; cases this
  rw [← hkhit, hk_eq, Function.iterate_one]

/-- When `cycPrev L x` satisfies `P`, it agrees with `cycPrev (L.filter P) x`. -/
lemma cycPrev_eq_filter_of_mem {L : List ℕ} (hL : L.Nodup) (P : ℕ → Bool)
    {x : ℕ} (hx : x ∈ L) (hPx : P x = true) (hprev : P (cycPrev L x) = true) :
    cycPrev L x = cycPrev (L.filter P) x := by
  obtain ⟨k, _, hkbad, hkhit⟩ := cycPrev_filter_reach hL P hx hPx
  have hk_eq : k = 1 := by
    by_contra hne
    have := hkbad 1 le_rfl (by omega)
    rw [Function.iterate_one, hprev] at this; cases this
  rw [← hkhit, hk_eq, Function.iterate_one]

/-- Every position of `extPosSet D₀ m seg` lies in `extPosSet (Lset ∪ D₀) m seg`. -/
lemma mem_allPos_of_ext {D₀ Lset : GaussDiagram 1} {m : ℕ} {seg : Fin m → ℕ × ℕ}
    {x : ℕ} (hx : x ∈ extPosSet D₀ m seg) : x ∈ extPosSet (Lset ∪ D₀) m seg := by
  rw [extPosSet_def, compPos_union]; rw [extPosSet_def] at hx
  simp only [Finset.mem_union] at hx ⊢; tauto

/-- Every position of `locPosSet Lset m seg` lies in `extPosSet (Lset ∪ D₀) m seg`. -/
lemma mem_allPos_of_loc {D₀ Lset : GaussDiagram 1} {m : ℕ} {seg : Fin m → ℕ × ℕ}
    {x : ℕ} (hx : x ∈ locPosSet Lset m seg) : x ∈ extPosSet (Lset ∪ D₀) m seg := by
  rw [extPosSet_def, compPos_union]; rw [locPosSet_def] at hx
  simp only [Finset.mem_union] at hx ⊢; tauto

/-- For `S ⊆ T`, sorting `S` equals filtering the sorted list of `T` by membership in `S`. -/
lemma sort_eq_filter_of_subset {S T : Finset ℕ} (hST : S ⊆ T) :
    S.sort (· ≤ ·) = (T.sort (· ≤ ·)).filter (fun z ↦ decide (z ∈ S)) := by
  classical
  apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h1 h2)
  · exact S.pairwise_sort (· ≤ ·)
  · exact (T.pairwise_sort (· ≤ ·)).filter _
  · refine (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·))
      ((T.sort_nodup (· ≤ ·)).filter _)).mpr fun z ↦ ?_
    simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hz ↦ ⟨hST hz, hz⟩, fun hz ↦ hz.2⟩

/-- The sorted exterior position list equals the filtered sorted union position list. -/
lemma L_ext_eq_filter (D₀ Lset : GaussDiagram 1) (m : ℕ) (seg : Fin m → ℕ × ℕ) :
    (extPosSet D₀ m seg).sort (· ≤ ·) =
      ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)).filter
        (fun z ↦ decide (z ∈ extPosSet D₀ m seg)) :=
  sort_eq_filter_of_subset fun _ ↦ mem_allPos_of_ext

/-- The sorted local position list equals the filtered sorted union position list. -/
lemma L_loc_eq_filter (D₀ Lset : GaussDiagram 1) (m : ℕ) (seg : Fin m → ℕ × ℕ) :
    (locPosSet Lset m seg).sort (· ≤ ·) =
      ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)).filter
        (fun z ↦ decide (z ∈ locPosSet Lset m seg)) :=
  sort_eq_filter_of_subset fun _ ↦ mem_allPos_of_loc

/-- The sorted crossing position list of `Lset ∪ D₀` equals the filtered union position list. -/
lemma L_D_eq_filter (D₀ Lset : GaussDiagram 1) (m : ℕ) (seg : Fin m → ℕ × ℕ) :
    (componentPositions (Lset ∪ D₀) 0).sort (· ≤ ·) =
      ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)).filter
        (fun z ↦ decide (z ∈ componentPositions (Lset ∪ D₀) 0)) :=
  sort_eq_filter_of_subset fun _ hz ↦
    extPosSet_def (Lset ∪ D₀) m seg ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz)

private lemma mem_compPos_avoids_seg {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    {x : ℕ} (hx : x ∈ componentPositions D₀ 0) (j : Fin m) :
    x < (seg j).1 ∨ (seg j).2 < x := by
  rcases mem_componentPositions.mp hx with ⟨b, hb, _, hb_eq⟩ | ⟨b, hb, _, hb_eq⟩
  · have h := avoidsSegment_lt_or_gt seg hseg (hav b hb j) false
    simp only [endptPos_def, Bool.false_eq_true, ↓reduceIte] at h; omega
  · have h := avoidsSegment_lt_or_gt seg hseg (hav b hb j) true
    simp only [endptPos_def, ↓reduceIte] at h; omega

private lemma mem_compPos_inside_seg {Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    {x : ℕ} (hx : x ∈ componentPositions Lset 0) :
    ∃ j : Fin m, (seg j).1 < x ∧ x < (seg j).2 := by
  rcases mem_componentPositions.mp hx with ⟨a, ha, _, ha_eq⟩ | ⟨a, ha, _, ha_eq⟩
  · rw [← ha_eq]; simpa [endptPos_def] using hinside a ha false
  · rw [← ha_eq]; simpa [endptPos_def] using hinside a ha true

/-- Away from segment inlets, `cycNext` on the exterior position list agrees with the union list. -/
lemma cycNext_ext_eq_all {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    {x : ℕ} (hx : x ∈ extPosSet D₀ m seg) (hx_nlo : ∀ i : Fin m, x ≠ (seg i).1) :
    cycNext ((extPosSet D₀ m seg).sort (· ≤ ·)) x =
      cycNext ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)) x := by
  classical
  let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
  have hnd_all := (extPosSet (Lset ∪ D₀) m seg).sort_nodup (· ≤ ·)
  have hsort_all := (extPosSet (Lset ∪ D₀) m seg).pairwise_sort (· ≤ ·)
  have hx_all : x ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_ext hx)
  have hy_all : cycNext L_all x ∈ L_all := cycNext_mem hx_all
  have hy_ext : cycNext L_all x ∈ extPosSet D₀ m seg := by
    by_contra hnot
    have hy_mem := (Finset.mem_sort (· ≤ ·)).mp hy_all
    rw [extPosSet_def, compPos_union] at hy_mem; rw [extPosSet_def] at hnot
    simp only [Finset.mem_union] at hy_mem
    have hy_L : cycNext L_all x ∈ componentPositions Lset 0 := by
      rcases hy_mem with ((hy | hy) | hy) | hy
      · exact hy
      · exact (hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hy))).elim
      · exact (hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hy))).elim
      · exact (hnot (Finset.mem_union_right _ hy)).elim
    obtain ⟨j, hj1, _⟩ := mem_compPos_inside_seg seg hinside hy_L
    have hlo_all : (seg j).1 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (by
      rw [extPosSet_def]; exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    have hnb := cycNext_no_lt hsort_all hnd_all hx_all hy_all rfl
    by_cases hlt : x < cycNext L_all x
    · have hxj : x < (seg j).1 := by
        rw [extPosSet_def] at hx; simp only [Finset.mem_union] at hx
        rcases hx with (hx | hx) | hx
        · have := mem_compPos_avoids_seg seg hseg hav hx j; omega
        · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hx_nlo i rfl).elim
        · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          by_cases hij : i = j
          · subst hij; have := hseg i; omega
          · have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
            have hi := hseg i; have hjj := hseg j; omega
      dsimp only [L_all] at hlt hj1
      exact hnb.1 hlt (seg j).1 hlo_all ⟨hxj, hj1⟩
    · have hle := (hnb.2 (Nat.le_of_not_lt hlt) (seg j).1 hlo_all).1
      dsimp only [L_all] at hj1 hle; omega
  rw [L_ext_eq_filter]
  exact (cycNext_eq_filter_of_mem hnd_all _ hx_all (decide_eq_true hx)
    (decide_eq_true hy_ext)).symm

/-- Away from segment outlets, `cycPrev` on the exterior position list agrees with the union
list. -/
lemma cycPrev_ext_eq_all {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    {x : ℕ} (hx : x ∈ extPosSet D₀ m seg) (hx_nhi : ∀ i : Fin m, x ≠ (seg i).2) :
    cycPrev ((extPosSet D₀ m seg).sort (· ≤ ·)) x =
      cycPrev ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)) x := by
  classical
  let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
  have hnd_all := (extPosSet (Lset ∪ D₀) m seg).sort_nodup (· ≤ ·)
  have hsort_all := (extPosSet (Lset ∪ D₀) m seg).pairwise_sort (· ≤ ·)
  have hx_all : x ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_ext hx)
  have hy_all : cycPrev L_all x ∈ L_all := cycPrev_mem hx_all
  have hy_ext : cycPrev L_all x ∈ extPosSet D₀ m seg := by
    by_contra hnot
    have hy_mem := (Finset.mem_sort (· ≤ ·)).mp hy_all
    rw [extPosSet_def, compPos_union] at hy_mem; rw [extPosSet_def] at hnot
    simp only [Finset.mem_union] at hy_mem
    have hy_L : cycPrev L_all x ∈ componentPositions Lset 0 := by
      rcases hy_mem with ((hy | hy) | hy) | hy
      · exact hy
      · exact (hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hy))).elim
      · exact (hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hy))).elim
      · exact (hnot (Finset.mem_union_right _ hy)).elim
    obtain ⟨j, _, hj2⟩ := mem_compPos_inside_seg seg hinside hy_L
    have hhi_all : (seg j).2 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (by
      rw [extPosSet_def]; exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hnb := cycPrev_no_lt hsort_all hnd_all hy_all hx_all rfl
    by_cases hlt : cycPrev L_all x < x
    · have hxj : (seg j).2 < x := by
        rw [extPosSet_def] at hx; simp only [Finset.mem_union] at hx
        rcases hx with (hx | hx) | hx
        · have := mem_compPos_avoids_seg seg hseg hav hx j; omega
        · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          by_cases hij : i = j
          · subst hij; have := hseg i; omega
          · have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
            have hi := hseg i; have hjj := hseg j; omega
        · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hx_nhi i rfl).elim
      dsimp only [L_all] at hlt hj2
      exact hnb.1 hlt (seg j).2 hhi_all ⟨hj2, hxj⟩
    · have hle := hnb.2 (Nat.le_of_not_lt hlt) (seg j).2 hhi_all
      dsimp only [L_all] at hj2 hle; omega
  rw [L_ext_eq_filter]
  exact (cycPrev_eq_filter_of_mem hnd_all _ hx_all (decide_eq_true hx)
    (decide_eq_true hy_ext)).symm

/-- Away from segment outlets, `cycNext` on the local position list agrees with the union list. -/
lemma cycNext_loc_eq_all {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    {x : ℕ} (hx : x ∈ locPosSet Lset m seg) (hx_nhi : ∀ i : Fin m, x ≠ (seg i).2) :
    cycNext ((locPosSet Lset m seg).sort (· ≤ ·)) x =
      cycNext ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)) x := by
  classical
  let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
  have hnd_all := (extPosSet (Lset ∪ D₀) m seg).sort_nodup (· ≤ ·)
  have hsort_all := (extPosSet (Lset ∪ D₀) m seg).pairwise_sort (· ≤ ·)
  have hx_all : x ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_loc hx)
  have ⟨i, _, hi2⟩ : ∃ i : Fin m, (seg i).1 ≤ x ∧ x < (seg i).2 := by
    rw [locPosSet_def] at hx; simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨i, h1, h2⟩ := mem_compPos_inside_seg seg hinside hx; exact ⟨i, h1.le, h2⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact ⟨i, le_rfl, hseg i⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hx_nhi i rfl).elim
  have hy_all : cycNext L_all x ∈ L_all := cycNext_mem hx_all
  have hhi_all : (seg i).2 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (by
    rw [extPosSet_def]; exact Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hnb := cycNext_no_lt hsort_all hnd_all hx_all hy_all rfl
  have hlt_xy : x < cycNext L_all x := by
    by_contra hle
    have hle' := (hnb.2 (Nat.le_of_not_lt hle) (seg i).2 hhi_all).2
    dsimp only [L_all] at hle hle'; omega
  have hy_le : cycNext L_all x ≤ (seg i).2 := by
    by_contra hgt
    have hlt' : (seg i).2 < cycNext L_all x := Nat.lt_of_not_le hgt
    dsimp only [L_all] at hlt_xy hlt'
    exact hnb.1 hlt_xy (seg i).2 hhi_all ⟨hi2, hlt'⟩
  have hy_loc : cycNext L_all x ∈ locPosSet Lset m seg := by
    have hy_mem := (Finset.mem_sort (· ≤ ·)).mp hy_all
    rw [extPosSet_def, compPos_union, locPosSet_def] at *
    simp only [Finset.mem_union] at hy_mem ⊢
    rcases hy_mem with ((hy | hy) | hy) | hy
    · exact Or.inl (Or.inl hy)
    · exfalso; have h_av := mem_compPos_avoids_seg seg hseg hav hy i
      dsimp only [L_all] at hlt_xy hy_le h_av; omega
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy
  rw [L_loc_eq_filter]
  exact (cycNext_eq_filter_of_mem hnd_all _ hx_all (decide_eq_true hx)
    (decide_eq_true hy_loc)).symm

/-- Away from segment inlets, `cycPrev` on the local position list agrees with the union list. -/
lemma cycPrev_loc_eq_all {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    {x : ℕ} (hx : x ∈ locPosSet Lset m seg) (hx_nlo : ∀ i : Fin m, x ≠ (seg i).1) :
    cycPrev ((locPosSet Lset m seg).sort (· ≤ ·)) x =
      cycPrev ((extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)) x := by
  classical
  let L_all := (extPosSet (Lset ∪ D₀) m seg).sort (· ≤ ·)
  have hnd_all := (extPosSet (Lset ∪ D₀) m seg).sort_nodup (· ≤ ·)
  have hsort_all := (extPosSet (Lset ∪ D₀) m seg).pairwise_sort (· ≤ ·)
  have hx_all : x ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (mem_allPos_of_loc hx)
  have ⟨i, hi1, _⟩ : ∃ i : Fin m, (seg i).1 < x ∧ x ≤ (seg i).2 := by
    rw [locPosSet_def] at hx; simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨i, h1, h2⟩ := mem_compPos_inside_seg seg hinside hx; exact ⟨i, h1, h2.le⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hx_nlo i rfl).elim
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact ⟨i, hseg i, le_rfl⟩
  have hy_all : cycPrev L_all x ∈ L_all := cycPrev_mem hx_all
  have hlo_all : (seg i).1 ∈ L_all := (Finset.mem_sort (· ≤ ·)).mpr (by
    rw [extPosSet_def]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hnb := cycPrev_no_lt hsort_all hnd_all hy_all hx_all rfl
  have hnb_n := cycNext_no_lt hsort_all hnd_all hy_all hx_all (cycNext_cycPrev hnd_all hx_all)
  have hlt_yx : cycPrev L_all x < x := by
    by_contra hle
    have hle' := (hnb_n.2 (Nat.le_of_not_lt hle) (seg i).1 hlo_all).1
    omega
  have hy_ge : (seg i).1 ≤ cycPrev L_all x := by
    by_contra hlt
    have hlt' : cycPrev L_all x < (seg i).1 := Nat.lt_of_not_le hlt
    dsimp only [L_all] at hlt_yx hlt'
    exact hnb.1 hlt_yx (seg i).1 hlo_all ⟨hlt', hi1⟩
  have hy_loc : cycPrev L_all x ∈ locPosSet Lset m seg := by
    have hy_mem := (Finset.mem_sort (· ≤ ·)).mp hy_all
    rw [extPosSet_def, compPos_union, locPosSet_def] at *
    simp only [Finset.mem_union] at hy_mem ⊢
    rcases hy_mem with ((hy | hy) | hy) | hy
    · exact Or.inl (Or.inl hy)
    · exfalso; have h_av := mem_compPos_avoids_seg seg hseg hav hy i
      dsimp only [L_all] at hlt_yx hy_ge h_av; omega
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy
  rw [L_loc_eq_filter]
  exact (cycPrev_eq_filter_of_mem hnd_all _ hx_all (decide_eq_true hx)
    (decide_eq_true hy_loc)).symm

/-- A crossing of `Lset ∪ D₀` with an endpoint in `locPosSet Lset m seg` belongs to `Lset`. -/
lemma mem_Lset_of_mem_locPosSet {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    {p : ↥(Lset ∪ D₀) × Bool} (hp : endptPos (p.1.1, p.2) ∈ locPosSet Lset m seg) :
    p.1.1 ∈ Lset := by
  rcases Finset.mem_union.mp p.1.2 with hpL | hpD
  · exact hpL
  · exfalso
    have h_av : ∀ i : Fin m, endptPos (p.1.1, p.2) < (seg i).1 ∨
      (seg i).2 < endptPos (p.1.1, p.2) :=
      fun i ↦ avoidsSegment_lt_or_gt seg hseg (hav p.1.1 hpD i) p.2
    rw [locPosSet_def] at hp; simp only [Finset.mem_union] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, h1, h2⟩ := mem_compPos_inside_seg seg hinside hp
      have := h_av i; omega
    · rcases Finset.mem_image.mp hp with ⟨i, _, hi⟩
      have := h_av i; rw [← hi] at this; exact absurd (hseg i) (by omega)
    · rcases Finset.mem_image.mp hp with ⟨i, _, hi⟩
      have := h_av i; rw [← hi] at this; exact absurd (hseg i) (by omega)

/-- A crossing of `Lset ∪ D₀` with an endpoint in `extPosSet D₀ m seg` belongs to `D₀`. -/
lemma mem_D0_of_mem_extPosSet {D₀ Lset : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hinside : ∀ a ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin m, (seg i).1 < endptPos (a, ih) ∧ endptPos (a, ih) < (seg i).2)
    {p : ↥(Lset ∪ D₀) × Bool} (hp : endptPos (p.1.1, p.2) ∈ extPosSet D₀ m seg) :
    p.1.1 ∈ D₀ := by
  rcases Finset.mem_union.mp p.1.2 with hpL | hpD
  · exfalso
    obtain ⟨i, hi1, hi2⟩ := hinside p.1.1 hpL p.2
    rw [extPosSet_def] at hp; simp only [Finset.mem_union] at hp
    rcases hp with (hp | hp) | hp
    · have := mem_compPos_avoids_seg seg hseg hav hp i; omega
    · rcases Finset.mem_image.mp hp with ⟨j, _, hj⟩
      by_cases hij : i = j
      · subst hij; omega
      · have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
        have hj' := hseg j; omega
    · rcases Finset.mem_image.mp hp with ⟨j, _, hj⟩
      by_cases hij : i = j
      · subst hij; omega
      · have hdj := disjointSegments_lt_or_gt seg hseg hdisj hij
        have hj' := hseg j; omega
  · exact hpD

end UnionPositionBridge

end PaperLib.KnotTheory.Virtual
