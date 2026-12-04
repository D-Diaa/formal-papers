/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.MiyazawaIndexWrithePoly.AffineIndexPoly
public import PaperLib.KnotTheory.Virtual.GaussParity.Reidemeister

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Manturov Gaussian-Parity Projection and Virtual Knot Separation

This module defines Manturov's Gaussian-parity projection on `1`-component virtual Gauss diagrams,
proves its functoriality under closed-circle virtual Reidemeister equivalence, and establishes
explicit virtual trefoil and `4`-crossing all-even separation theorems distinguishing the
Henrich--Cheng--Gao--Miyazawa affine index polynomial from Kauffman's odd writhe and from the
parity projection. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.KnotTheory.Virtual.manturovParityProjection`: Manturov's Gaussian-parity projection
  retaining precisely the even-parity crossings of a `1`-component Gauss diagram.
* `PaperLib.KnotTheory.Virtual.fourCrossingEvenNonClassicalDiagram`: canonical `4`-crossing
  all-even non-classical virtual Gauss diagram `D₄`.

## Main results

* `PaperLib.KnotTheory.Virtual.manturovParityProjection_def`,
  `PaperLib.KnotTheory.Virtual.manturovParityProjection_empty`,
  `PaperLib.KnotTheory.Virtual.mem_manturovParityProjection`,
  `PaperLib.KnotTheory.Virtual.manturovParityProjection_eq_self_of_isAllEven`,
  `PaperLib.KnotTheory.Virtual.manturovParityProjection_reparamDiagram`: defining formula, boundary
  values, all-even fixed-point property, and reparametrization equivariance.
* `PaperLib.KnotTheory.Virtual.manturovGaussianParity_projection_functorial`: functoriality of
  `manturovParityProjection` under closed-circle virtual Reidemeister equivalence.
* `PaperLib.KnotTheory.Virtual.virtualTrefoilDiagram_oddWrithe_indexPoly_nonClassical`: odd writhe,
  affine index polynomial, trivial parity projection, chirality, and non-classicality of `K_{3.1}`.
* `PaperLib.KnotTheory.Virtual.fourCrossingEvenNonClassicalDiagram_def`,
  `PaperLib.KnotTheory.Virtual.fourCrossingEvenNonClassicalDiagram_indexPoly_separation`: separation
  of the affine index polynomial from Kauffman's odd writhe and Manturov's parity projection on
  `D₄`.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics
  **175**, Springer-Verlag, New York, Chapters 1 and 2, ISBN 0-387-98254-X.
* V. O. Manturov, *Parity in knot theory*, Mat. Sb. **201** (2010), no. 5, 65–110; English
  transl. in Sb. Math. **201** (2010), 693–733.
* L. H. Kauffman, *A self-linking invariant of virtual knots*, Fund. Math. **184** (2004),
  135–158.
* A. Henrich, *A sequence of degree one Vassiliev invariants for virtual knots*, J. Knot Theory
  Ramifications **19** (2010), no. 4, 461–487.
* Z. Cheng and H. Gao, *A polynomial invariant of virtual links*, J. Knot Theory Ramifications
  **22** (2013), no. 12, 1341002.
* L. H. Kauffman, *An affine index polynomial invariant of virtual knots*, J. Knot Theory
  Ramifications **22** (2013), no. 4, 1340007.

## Tags

virtual knot, Gauss diagram, Manturov parity, parity projection, affine index polynomial, odd writhe
-/

public section

open KnotTheory.FaryMilnorVirtualDelsarte

namespace PaperLib.KnotTheory.Virtual

private lemma cyclicShiftCoord_injOn {pMin pMax : ℕ} :
    Set.InjOn (cyclicShiftCoord (0 : Fin 1) pMin pMax 0) {p | p < pMax} := by
  intro x hx y hy hxy
  change x < pMax at hx
  change y < pMax at hy
  simp only [cyclicShiftCoord_def, true_and] at hxy
  split_ifs at hxy <;> omega

private lemma avoidsSegment_pos {b : GaussArrow 1} {p q : ℕ} (h : AvoidsSegment b 0 p q) :
    (b.tailPos < min p q ∨ max p q < b.tailPos) ∧
      (b.headPos < min p q ∨ max p q < b.headPos) := by
  rw [avoidsSegment_iff] at h
  exact ⟨h.1 (Fin.eq_zero _), h.2 (Fin.eq_zero _)⟩

private lemma ne_of_isPositive_true_false {a b : GaussArrow 1}
    (ha : a.isPositive = true) (hb : b.isPositive = false) : a ≠ b := fun heq ↦ by
  have := congrArg GaussArrow.isPositive heq
  rw [ha, hb] at this
  exact Bool.noConfusion this

private lemma notMem_insert1 {α : Type*} [DecidableEq α] {x y : α} {s : Finset α}
    (hxy : x ≠ y) (hx : x ∉ s) : x ∉ insert y s :=
  fun hm ↦ (Finset.mem_insert.mp hm).elim hxy hx

private lemma notMem_insert2 {α : Type*} [DecidableEq α] {x y z : α} {s : Finset α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hx : x ∉ s) : x ∉ insert y (insert z s) :=
  notMem_insert1 hxy (notMem_insert1 hxz hx)

private lemma sum_erase_insert3 {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a₁ a₂ a₃ y : α} {D₀ : Finset α} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1 : a₁ ∉ D₀) (h2 : a₂ ∉ D₀) (h3 : a₃ ∉ D₀) (hy : y ∈ D₀) (F : α → M) :
    ∑ x ∈ (insert a₁ (insert a₂ (insert a₃ D₀))).erase y, F x =
      F a₁ + F a₂ + F a₃ + ∑ x ∈ D₀.erase y, F x := by
  rw [Finset.erase_insert_of_ne (by rintro rfl; exact h1 hy),
    Finset.erase_insert_of_ne (by rintro rfl; exact h2 hy),
    Finset.erase_insert_of_ne (by rintro rfl; exact h3 hy),
    Finset.sum_insert (notMem_insert2 h12 h13 fun hm ↦ h1 (Finset.mem_of_mem_erase hm)),
    Finset.sum_insert (notMem_insert1 h23 fun hm ↦ h2 (Finset.mem_of_mem_erase hm)),
    Finset.sum_insert fun hm ↦ h3 (Finset.mem_of_mem_erase hm), ← add_assoc, ← add_assoc]

/-!
## 1. Manturov Gaussian-Parity Projection
-/

/-- Manturov Gaussian-parity projection on `1`-component Gauss diagrams: retains precisely the
even-parity crossings of `D`. -/
def manturovParityProjection (D : GaussDiagram 1) : GaussDiagram 1 :=
  D.filter fun a ↦ Even (innerEndpointCount a D)

/-- Unfolding lemma for `manturovParityProjection`. -/
theorem manturovParityProjection_def (D : GaussDiagram 1) :
    manturovParityProjection D = D.filter fun a ↦ Even (innerEndpointCount a D) := (rfl)

/-- The Manturov parity projection of the empty diagram is empty. -/
@[simp, grind =] lemma manturovParityProjection_empty : manturovParityProjection ∅ = ∅ := by
  simp [manturovParityProjection_def]

/-- Membership characterization for `manturovParityProjection`. -/
@[simp, grind =] lemma mem_manturovParityProjection {D : GaussDiagram 1} {a : GaussArrow 1} :
    a ∈ manturovParityProjection D ↔ a ∈ D ∧ Even (innerEndpointCount a D) := by
  simp [manturovParityProjection_def]

/-- The Manturov parity projection fixes every all-even `1`-component Gauss diagram. -/
theorem manturovParityProjection_eq_self_of_isAllEven {D : GaussDiagram 1} (hD : IsAllEven D) :
    manturovParityProjection D = D := by
  ext a
  simp only [mem_manturovParityProjection, and_iff_left_iff_imp]
  exact hD a

/-- Strict monotone reparametrization commutes with `manturovParityProjection`. -/
@[simp] lemma manturovParityProjection_reparamDiagram {f : Fin 1 → ℕ → ℕ}
    (hf : StrictMono (f 0)) (D : GaussDiagram 1) :
    manturovParityProjection (reparamDiagram f D) =
      reparamDiagram f (manturovParityProjection D) := by
  have hf' : ∀ i : Fin 1, StrictMono (f i) := fun i ↦ by rw [Fin.eq_zero i]; exact hf
  ext x
  simp only [mem_manturovParityProjection, mem_reparamDiagram]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hev⟩
    exact ⟨a, ⟨ha, (innerEndpointCount_reparamDiagram hf' a D) ▸ hev⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hev⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (innerEndpointCount_reparamDiagram hf' a D).symm ▸ hev⟩

private lemma innerPointIndicator_eq_of_avoidsSegment {b : GaussArrow 1} {p q : ℕ}
    (hav : AvoidsSegment b 0 p q) :
    innerPointIndicator b 0 p = innerPointIndicator b 0 q := by
  obtain ⟨ht, hh⟩ := avoidsSegment_pos hav
  simp only [innerPointIndicator_def, Fin.eq_zero b.tailComp, Fin.eq_zero b.headComp, true_and]
  split_ifs <;> omega

private lemma even_innerContrib_of_avoids {b a : GaussArrow 1}
    (hav : AvoidsSegment b 0 a.tailPos a.headPos) : Even (innerContrib b a) := by
  rw [innerContrib_def, Fin.eq_zero a.tailComp, Fin.eq_zero a.headComp,
    innerPointIndicator_eq_of_avoidsSegment hav]
  exact ⟨innerPointIndicator b 0 a.headPos, by omega⟩

private lemma even_innerContrib_pair_of_avoids {b aPos aNeg : GaussArrow 1}
    (h1 : AvoidsSegment b 0 aPos.tailPos aNeg.tailPos)
    (h2 : AvoidsSegment b 0 aPos.headPos aNeg.headPos) :
    Even (innerContrib b aPos + innerContrib b aNeg) := by
  rw [innerContrib_def, innerContrib_def, Fin.eq_zero aPos.tailComp, Fin.eq_zero aPos.headComp,
    Fin.eq_zero aNeg.tailComp, Fin.eq_zero aNeg.headComp,
    innerPointIndicator_eq_of_avoidsSegment h1, innerPointIndicator_eq_of_avoidsSegment h2]
  exact ⟨innerPointIndicator b 0 aNeg.tailPos + innerPointIndicator b 0 aNeg.headPos, by omega⟩

private lemma even_innerContrib_add_comm {x y : GaussArrow 1}
    (hdisj : x.DisjointEndpoints y) : Even (innerContrib x y + innerContrib y x) := by
  simp only [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
    GaussArrow.headEndpoint_def, Fin.eq_zero, ne_eq, Prod.mk.injEq, true_and] at hdisj
  simp only [Nat.even_iff, innerContrib_def, innerPointIndicator_def, Fin.eq_zero, true_and]
  split_ifs <;> omega

private lemma innerContrib_eq_of_disjointSegments_avoids {a₁ a₂ b : GaussArrow 1}
    (hdisj : DisjointSegments a₁.tailPos a₂.tailPos a₁.headPos a₂.headPos)
    (hbT : AvoidsSegment b 0 a₁.tailPos a₂.tailPos)
    (hbH : AvoidsSegment b 0 a₁.headPos a₂.headPos) : innerContrib a₁ b = innerContrib a₂ b := by
  obtain ⟨ht1, ht2⟩ := avoidsSegment_pos hbT
  obtain ⟨hh1, hh2⟩ := avoidsSegment_pos hbH
  have hdisj' := (disjointSegments_iff _ _ _ _).mp hdisj
  simp only [innerContrib_def, innerPointIndicator_def, Fin.eq_zero, true_and]
  rcases hdisj'.2.2 with _ | _ <;>
    exact congrArg₂ (· + ·) (by split_ifs <;> omega) (by split_ifs <;> omega)

private lemma innerPointIndicator_eq_of_avoids {t₁ t₂ h₁ h₂ r : ℕ}
    (hdisj : DisjointSegments t₁ t₂ h₁ h₂) (ht : r < min t₁ t₂ ∨ max t₁ t₂ < r)
    (hh : r < min h₁ h₂ ∨ max h₁ h₂ < r) (s₁ s₂ : Bool) :
    innerPointIndicator (⟨0, t₁, 0, h₁, s₁⟩ : GaussArrow 1) 0 r =
      innerPointIndicator (⟨0, t₂, 0, h₂, s₂⟩ : GaussArrow 1) 0 r := by
  have := (disjointSegments_iff _ _ _ _).mp hdisj
  simp only [innerPointIndicator_def, true_and]
  rcases this.2.2 with _ | _ <;> split_ifs <;> omega

private lemma manturovParityProjection_omega1 {a : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsIsolatedArrow a D) :
    ClosedCircleReidemeisterEquiv (manturovParityProjection D)
      (manturovParityProjection (insert a D)) := by
  rcases (isIsolatedArrow_iff a D).mp h with ⟨ha, hcomp, hne, hav⟩
  have hav0 : ∀ b ∈ D, AvoidsSegment b 0 a.tailPos a.headPos := fun b hb ↦
    Fin.eq_zero a.tailComp ▸ hav b hb
  -- Step 1: The isolated arrow `a` receives `0` or `2` inner endpoints from each `b ∈ D`.
  have haeven : Even (innerEndpointCount a (insert a D)) := by
    rw [innerEndpointCount_def, Finset.erase_insert ha]
    refine Finset.sum_induction _ Even (fun _ _ x y ↦ x.add y) Even.zero fun b hb ↦ ?_
    obtain ⟨ht, hh⟩ := avoidsSegment_pos (hav0 b hb)
    simp only [Nat.even_iff, innerContrib_def, innerPointIndicator_def, Fin.eq_zero, true_and]
    split_ifs <;> omega
  -- Step 2: Every spectator `b ∈ D` preserves its inner endpoint parity.
  have hmem : ∀ b ∈ D, Even (innerEndpointCount b (insert a D)) ↔ Even (innerEndpointCount b D) :=
    fun b hb ↦ by
      have hba : a ≠ b := fun e ↦ ha (e ▸ hb)
      rw [innerEndpointCount_def, innerEndpointCount_def, Finset.erase_insert_of_ne hba,
        Finset.sum_insert fun hm ↦ ha (Finset.mem_of_mem_erase hm), Nat.even_add]
      simp [even_innerContrib_of_avoids (hav0 b hb)]
  -- Step 3: Conclude that `manturovParityProjection (insert a D)` is an `Ω₁` move on `P(D)`.
  have heq : manturovParityProjection (insert a D) = insert a (manturovParityProjection D) := by
    ext x
    simp only [mem_manturovParityProjection, Finset.mem_insert]
    by_cases hx : x = a
    · subst hx; simp [haeven]
    · simp only [hx, false_or, and_congr_right_iff]; exact fun hxd ↦ hmem x hxd
  rw [heq]
  exact .ofBased (.omega1 ((isIsolatedArrow_iff a (manturovParityProjection D)).mpr
    ⟨fun hm ↦ ha (mem_manturovParityProjection.mp hm).1, hcomp, hne,
      fun b hb ↦ hav b (mem_manturovParityProjection.mp hb).1⟩))

private lemma manturovParityProjection_omega2 {aPos aNeg : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsOmega2Pair aPos aNeg D) :
    ClosedCircleReidemeisterEquiv (manturovParityProjection D)
      (manturovParityProjection (insert aPos (insert aNeg D))) := by
  rcases (isOmega2Pair_iff aPos aNeg D).mp h with
    ⟨hposN, hnegN, hposS, hnegS, hc1, hc2, hneT, hneH, hdisj, hav⟩
  have hnePN := ne_of_isPositive_true_false hposS hnegS
  have hdisj' := hdisj ((Fin.eq_zero aPos.tailComp).trans (Fin.eq_zero aPos.headComp).symm)
  have hav0 : ∀ b ∈ D, AvoidsSegment b 0 aPos.tailPos aNeg.tailPos ∧
      AvoidsSegment b 0 aPos.headPos aNeg.headPos := fun b hb ↦ by
    have hb' := hav b hb
    rw [Fin.eq_zero aPos.tailComp, Fin.eq_zero aPos.headComp] at hb'
    exact hb'
  let D' := insert aPos (insert aNeg D)
  -- Step 1: Every spectator `b ∈ D` preserves its inner endpoint parity.
  have hmem : ∀ b ∈ D, Even (innerEndpointCount b D') ↔ Even (innerEndpointCount b D) :=
    fun b hb ↦ by
      rw [innerEndpointCount_def, innerEndpointCount_def,
        Finset.erase_insert_of_ne (by rintro rfl; exact hposN hb),
        Finset.erase_insert_of_ne (by rintro rfl; exact hnegN hb),
        Finset.sum_insert (by simp [hnePN, hposN]),
        Finset.sum_insert (fun hm ↦ hnegN (Finset.mem_of_mem_erase hm)),
        ← add_assoc, Nat.even_add]
      simp [even_innerContrib_pair_of_avoids (hav0 b hb).1 (hav0 b hb).2]
  -- Step 2: The bigon arrows `aPos` and `aNeg` share the same inner endpoint parity.
  have hpair : Even (innerEndpointCount aPos D') ↔ Even (innerEndpointCount aNeg D') := by
    have hsumD : ∑ b ∈ D, innerContrib aPos b = ∑ b ∈ D, innerContrib aNeg b :=
      Finset.sum_congr rfl fun b hb ↦
        innerContrib_eq_of_disjointSegments_avoids hdisj' (hav0 b hb).1 (hav0 b hb).2
    have hdisj_arrows : aPos.DisjointEndpoints aNeg := by
      have hd := (disjointSegments_iff _ _ _ _).mp hdisj'
      simp only [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
        GaussArrow.headEndpoint_def, Fin.eq_zero, ne_eq, Prod.mk.injEq, true_and]
      rcases hd.2.2 with _ | _ <;> exact ⟨by omega, by omega, by omega, by omega⟩
    have hcross : Even (innerContrib aPos aNeg) ↔ Even (innerContrib aNeg aPos) :=
      Nat.even_add.mp (even_innerContrib_add_comm hdisj_arrows)
    rw [innerEndpointCount_def, innerEndpointCount_def,
      Finset.erase_insert (by simp [hnePN, hposN]), Finset.erase_insert_of_ne hnePN,
      Finset.erase_insert hnegN, Finset.sum_insert hnegN, Finset.sum_insert hposN,
      Nat.even_add, Nat.even_add, hsumD, hcross]
  -- Step 3: Either both bigon arrows are even (`Ω₂` on `P(D)`) or both are odd (`P(D') = P(D)`).
  by_cases hev : Even (innerEndpointCount aPos D')
  · have hev' : Even (innerEndpointCount aNeg D') := hpair.mp hev
    dsimp only [D'] at hev hev'
    have heq : manturovParityProjection D' =
        insert aPos (insert aNeg (manturovParityProjection D)) := by
      ext x
      simp only [mem_manturovParityProjection, Finset.mem_insert, D']
      by_cases hxp : x = aPos
      · subst hxp; simp [hev]
      · by_cases hxn : x = aNeg
        · subst hxn; simp [hev']
        · simp only [hxp, hxn, false_or, and_congr_right_iff]; exact fun hxd ↦ hmem x hxd
    rw [heq]
    exact .ofBased (.omega2 ((isOmega2Pair_iff aPos aNeg (manturovParityProjection D)).mpr
      ⟨fun hm ↦ hposN (mem_manturovParityProjection.mp hm).1,
        fun hm ↦ hnegN (mem_manturovParityProjection.mp hm).1,
        hposS, hnegS, hc1, hc2, hneT, hneH, hdisj,
        fun b hb ↦ hav b (mem_manturovParityProjection.mp hb).1⟩))
  · have hev' : ¬Even (innerEndpointCount aNeg D') := fun hn ↦ hev (hpair.mpr hn)
    have heq : manturovParityProjection D' = manturovParityProjection D := by
      ext x
      simp only [mem_manturovParityProjection, D', Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hx, hex⟩
        · exact absurd hex hev
        · exact absurd hex hev'
        · exact ⟨hx, (hmem x hx).mp hex⟩
      · rintro ⟨hx, hex⟩; exact ⟨Or.inr (Or.inr hx), (hmem x hx).mpr hex⟩
    rw [heq]
    exact .refl _

private def shiftLeftFn (m M x : ℕ) : ℕ :=
  if x < m then x else if x = m then M else if x ≤ M then x + M else x + 2 * M + 1

private def shiftRightFn (M x : ℕ) : ℕ :=
  if x ≤ M then x else x + 2 * M + 1

private lemma strictMono_shiftLeftFn {m M : ℕ} (hmm : m < M) : StrictMono (shiftLeftFn m M) :=
  fun _ _ _ ↦ by dsimp only [shiftLeftFn]; split_ifs <;> omega

private lemma strictMono_shiftRightFn (M : ℕ) : StrictMono (shiftRightFn M) :=
  fun _ _ _ ↦ by dsimp only [shiftRightFn]; split_ifs <;> omega

private lemma shiftLeftFn_eq_shiftRightFn {m M x : ℕ} (hmm : m < M) (hx : x < m ∨ M < x) :
    shiftLeftFn m M x = shiftRightFn M x := by
  dsimp only [shiftLeftFn, shiftRightFn]
  split_ifs <;> omega

private lemma reparamDiagram_shiftFn_eq (P₀ : GaussDiagram 1) {m M : ℕ} (hmm : m < M)
    (hP : ∀ b ∈ P₀, AvoidsSegment b 0 m M) :
    reparamDiagram (fun _ ↦ shiftLeftFn m M) P₀ = reparamDiagram (fun _ ↦ shiftRightFn M) P₀ := by
  rw [reparamDiagram_def, reparamDiagram_def]
  refine Finset.image_congr fun b hb ↦ ?_
  obtain ⟨ht, hh⟩ := avoidsSegment_pos (hP b hb)
  rw [min_eq_left hmm.le, max_eq_right hmm.le] at ht hh
  simp only [GaussArrow.reparam_def, shiftLeftFn_eq_shiftRightFn hmm ht,
    shiftLeftFn_eq_shiftRightFn hmm hh]

private lemma gaussReidemeisterEquiv_insert_shiftTailLt (P₀ : GaussDiagram 1) {m M y : ℕ}
    {s : Bool} (hmm : m < M) (hy : y < m ∨ M < y) (hP : ∀ b ∈ P₀, AvoidsSegment b 0 m M) :
    GaussReidemeisterEquiv (insert ⟨0, m, 0, y, s⟩ P₀) (insert ⟨0, M, 0, y, s⟩ P₀) := by
  have heq : reparamDiagram (fun _ ↦ shiftLeftFn m M) (insert ⟨0, m, 0, y, s⟩ P₀) =
      reparamDiagram (fun _ ↦ shiftRightFn M) (insert ⟨0, M, 0, y, s⟩ P₀) := by
    rw [reparamDiagram_def, reparamDiagram_def, Finset.image_insert, Finset.image_insert,
      ← reparamDiagram_def, ← reparamDiagram_def, reparamDiagram_shiftFn_eq P₀ hmm hP]
    congr 1
    simp only [GaussArrow.reparam_def, shiftLeftFn_eq_shiftRightFn hmm hy,
      show shiftLeftFn m M m = M by dsimp [shiftLeftFn]; split_ifs <;> omega,
      show shiftRightFn M M = M by dsimp [shiftRightFn]; split_ifs <;> omega]
  exact (.trans (.reparam fun _ ↦ strictMono_shiftLeftFn hmm)
    (heq ▸ .symm (.reparam fun _ ↦ strictMono_shiftRightFn M)))

private lemma gaussReidemeisterEquiv_insert_shiftHeadLt (P₀ : GaussDiagram 1) {x m M : ℕ}
    {s : Bool} (hmm : m < M) (hx : x < m ∨ M < x) (hP : ∀ b ∈ P₀, AvoidsSegment b 0 m M) :
    GaussReidemeisterEquiv (insert ⟨0, x, 0, m, s⟩ P₀) (insert ⟨0, x, 0, M, s⟩ P₀) := by
  have heq : reparamDiagram (fun _ ↦ shiftLeftFn m M) (insert ⟨0, x, 0, m, s⟩ P₀) =
      reparamDiagram (fun _ ↦ shiftRightFn M) (insert ⟨0, x, 0, M, s⟩ P₀) := by
    rw [reparamDiagram_def, reparamDiagram_def, Finset.image_insert, Finset.image_insert,
      ← reparamDiagram_def, ← reparamDiagram_def, reparamDiagram_shiftFn_eq P₀ hmm hP]
    congr 1
    simp only [GaussArrow.reparam_def, shiftLeftFn_eq_shiftRightFn hmm hx,
      show shiftLeftFn m M m = M by dsimp [shiftLeftFn]; split_ifs <;> omega,
      show shiftRightFn M M = M by dsimp [shiftRightFn]; split_ifs <;> omega]
  exact (.trans (.reparam fun _ ↦ strictMono_shiftLeftFn hmm)
    (heq ▸ .symm (.reparam fun _ ↦ strictMono_shiftRightFn M)))

private lemma avoidsSegment_of_lt_bound {P₀ : GaussDiagram 1} {m M : ℕ} (hmm : m < M)
    (hP : ∀ b ∈ P₀, AvoidsSegment b 0 m M) :
    ∀ b ∈ P₀, AvoidsSegment b 0 m M := fun b hb ↦ by
  obtain ⟨ht, hh⟩ := avoidsSegment_pos (hP b hb)
  rw [avoidsSegment_iff, min_eq_left hmm.le, max_eq_right hmm.le] at *
  exact ⟨fun _ ↦ ht, fun _ ↦ hh⟩

private lemma gaussReidemeisterEquiv_insert_shiftSegs (P₀ : GaussDiagram 1)
    {u₁ u₂ v₁ v₂ : ℕ} (s : Bool) (hdisj : DisjointSegments u₁ u₂ v₁ v₂)
    (hav : ∀ b ∈ P₀, AvoidsSegment b 0 u₁ u₂ ∧ AvoidsSegment b 0 v₁ v₂) :
    GaussReidemeisterEquiv (insert ⟨0, u₁, 0, v₁, s⟩ P₀) (insert ⟨0, u₂, 0, v₂, s⟩ P₀) := by
  have stepTail (x₁ x₂ y : ℕ) (hx : x₁ ≠ x₂) (hy : y < min x₁ x₂ ∨ max x₁ x₂ < y)
      (hP : ∀ b ∈ P₀, AvoidsSegment b 0 x₁ x₂) :
      GaussReidemeisterEquiv (insert ⟨0, x₁, 0, y, s⟩ P₀) (insert ⟨0, x₂, 0, y, s⟩ P₀) := by
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hy
      exact gaussReidemeisterEquiv_insert_shiftTailLt P₀ hlt hy
        (avoidsSegment_of_lt_bound hlt hP)
    · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hy
      exact (gaussReidemeisterEquiv_insert_shiftTailLt P₀ hlt hy
        fun b hb ↦ (hP b hb).swap).symm
  have stepHead (x y₁ y₂ : ℕ) (hy : y₁ ≠ y₂) (hx : x < min y₁ y₂ ∨ max y₁ y₂ < x)
      (hP : ∀ b ∈ P₀, AvoidsSegment b 0 y₁ y₂) :
      GaussReidemeisterEquiv (insert ⟨0, x, 0, y₁, s⟩ P₀) (insert ⟨0, x, 0, y₂, s⟩ P₀) := by
    rcases lt_or_gt_of_ne hy with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hx
      exact gaussReidemeisterEquiv_insert_shiftHeadLt P₀ hlt hx
        (avoidsSegment_of_lt_bound hlt hP)
    · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hx
      exact (gaussReidemeisterEquiv_insert_shiftHeadLt P₀ hlt hx
        fun b hb ↦ (hP b hb).swap).symm
  have hd := (disjointSegments_iff _ _ _ _).mp hdisj
  have hv₁ : v₁ < min u₁ u₂ ∨ max u₁ u₂ < v₁ := by rcases hd.2.2 with _ | _ <;> omega
  have hu₂ : u₂ < min v₁ v₂ ∨ max v₁ v₂ < u₂ := by rcases hd.2.2 with _ | _ <;> omega
  exact (stepTail u₁ u₂ v₁ hd.1 hv₁ fun b hb ↦ (hav b hb).1).trans
    (stepHead u₂ v₁ v₂ hd.2.1 hu₂ fun b hb ↦ (hav b hb).2)

private lemma innerIndicator_swap_mod_two {u₁ v₁ u₂ v₂ : ℕ} (h12 : DisjointSegments u₁ v₁ u₂ v₂)
    (s₁ s₂ : Bool) :
    (innerPointIndicator (⟨0, u₁, 0, u₂, s₁⟩ : GaussArrow 1) 0 v₁ +
      innerPointIndicator (⟨0, u₁, 0, u₂, s₁⟩ : GaussArrow 1) 0 v₂) % 2 =
    (innerPointIndicator (⟨0, v₁, 0, v₂, s₂⟩ : GaussArrow 1) 0 u₁ +
      innerPointIndicator (⟨0, v₁, 0, v₂, s₂⟩ : GaussArrow 1) 0 u₂) % 2 := by
  have := (disjointSegments_iff _ _ _ _).mp h12
  simp only [innerPointIndicator_def, true_and]
  rcases this.2.2 with _ | _ <;> split_ifs <;> omega

private lemma innerIndicator_eq_xor {u₁ v₁ u₂ v₂ r : ℕ} (h12 : DisjointSegments u₁ v₁ u₂ v₂)
    (hr1 : r < min u₁ v₁ ∨ max u₁ v₁ < r) (hr2 : r < min u₂ v₂ ∨ max u₂ v₂ < r) (s : Bool) :
    innerPointIndicator (⟨0, u₁, 0, u₂, s⟩ : GaussArrow 1) 0 r =
      if decide (max u₁ v₁ < r) ≠ decide (max u₂ v₂ < r) then 1 else 0 := by
  have := (disjointSegments_iff _ _ _ _).mp h12
  simp only [innerPointIndicator_def, true_and, ne_eq, decide_eq_decide]
  rcases this.2.2 with _ | _ <;> split_ifs <;> omega

private lemma disjointSegments_endpoint_avoids {a b c d : ℕ} (h : DisjointSegments a b c d) :
    (c < min a b ∨ max a b < c) ∧ (d < min a b ∨ max a b < d) := by
  have := ((disjointSegments_iff _ _ _ _).mp h).2.2
  rcases this with _ | _ <;> exact ⟨by omega, by omega⟩

private lemma omega3_pair_even {u₁ v₁ u₂ v₂ r₁ r₂ : ℕ} {s : Bool} {D₀ : GaussDiagram 1}
    (hd : DisjointSegments u₁ v₁ u₂ v₂)
    (hr1u : r₁ < min u₁ v₁ ∨ max u₁ v₁ < r₁) (hr1v : r₁ < min u₂ v₂ ∨ max u₂ v₂ < r₁)
    (hr2u : r₂ < min u₁ v₁ ∨ max u₁ v₁ < r₂) (hr2v : r₂ < min u₂ v₂ ∨ max u₂ v₂ < r₂)
    (hav : ∀ b ∈ D₀, AvoidsSegment b 0 u₁ v₁ ∧ AvoidsSegment b 0 u₂ v₂) :
    (innerPointIndicator (⟨0, v₁, 0, v₂, s⟩ : GaussArrow 1) 0 u₁ +
      innerPointIndicator (⟨0, v₁, 0, v₂, s⟩ : GaussArrow 1) 0 u₂ +
      innerPointIndicator (⟨0, v₁, 0, v₂, s⟩ : GaussArrow 1) 0 r₁ +
      innerPointIndicator (⟨0, v₁, 0, v₂, s⟩ : GaussArrow 1) 0 r₂ +
      ∑ b ∈ D₀, innerContrib ⟨0, v₁, 0, v₂, s⟩ b) % 2 =
    (innerPointIndicator (⟨0, u₁, 0, u₂, s⟩ : GaussArrow 1) 0 v₁ +
      innerPointIndicator (⟨0, u₁, 0, u₂, s⟩ : GaussArrow 1) 0 v₂ +
      innerPointIndicator (⟨0, u₁, 0, u₂, s⟩ : GaussArrow 1) 0 r₂ +
      innerPointIndicator (⟨0, u₁, 0, u₂, s⟩ : GaussArrow 1) 0 r₁ +
      ∑ b ∈ D₀, innerContrib ⟨0, u₁, 0, u₂, s⟩ b) % 2 := by
  have hD : ∑ b ∈ D₀, innerContrib ⟨0, v₁, 0, v₂, s⟩ b =
      ∑ b ∈ D₀, innerContrib ⟨0, u₁, 0, u₂, s⟩ b :=
    Finset.sum_congr rfl fun b hb ↦
      innerContrib_eq_of_disjointSegments_avoids hd.swap_left.swap_right
        (hav b hb).1.swap (hav b hb).2.swap
  have hr1 := (innerPointIndicator_eq_of_avoids hd hr1u hr1v s s).symm
  have hr2 := (innerPointIndicator_eq_of_avoids hd hr2u hr2v s s).symm
  have hsw := innerIndicator_swap_mod_two hd s s
  rw [hD, hr1, hr2]
  omega

private lemma manturovParityProjection_insert3_single {x y z : GaussArrow 1}
    {D₀ D₁ : GaussDiagram 1} (hD : D₁ = insert x (insert y (insert z D₀)))
    (hex : Even (innerEndpointCount x D₁))
    (hny : ¬Even (innerEndpointCount y D₁))
    (hnz : ¬Even (innerEndpointCount z D₁)) :
    manturovParityProjection D₁ = insert x (D₀.filter fun b ↦ Even (innerEndpointCount b D₁)) := by
  ext a
  simp only [mem_manturovParityProjection, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro ⟨ha, hea⟩
    rw [hD] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact absurd hea hny
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact absurd hea hnz
        · exact Or.inr ⟨ha, hea⟩
  · rintro (rfl | ⟨ha, hea⟩)
    · exact ⟨hD ▸ Finset.mem_insert_self _ _, hex⟩
    · refine ⟨hD ▸ ?_, hea⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))

private lemma manturovParityProjection_omega3 {D D' : GaussDiagram 1} (h : IsOmega3Move D D') :
    ClosedCircleReidemeisterEquiv (manturovParityProjection D)
      (manturovParityProjection D') := by
  rcases h with ⟨D₀, c₁, c₂, c₃, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃,
    rfl, rfl, ha12, ha23, ha13, hap12, hap23, hap13,
    hp1, hp2, hp3, h12, h23, h13, _, hav⟩
  obtain rfl : c₁ = 0 := Fin.eq_zero _
  obtain rfl : c₂ = 0 := Fin.eq_zero _
  obtain rfl : c₃ = 0 := Fin.eq_zero _
  have h12' := h12 rfl; have h23' := h23 rfl; have h13' := h13 rfl
  set a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩; set a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
  set a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩; set a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
  set a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩; set a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
  have hne {u₁ v₁ u₂ v₂ : ℕ} {b₁ b₂ : Bool} (h : u₁ ≠ u₂) :
      (⟨0, u₁, 0, v₁, b₁⟩ : GaussArrow 1) ≠ ⟨0, u₂, 0, v₂, b₂⟩ :=
    fun e ↦ h (congrArg GaussArrow.tailPos e)
  have hdisj_ne {u₁ v₁ u₂ v₂ : ℕ} (hd : DisjointSegments u₁ v₁ u₂ v₂) :
      u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
    rw [disjointSegments_iff] at hd
    rcases hd.2.2 with _ | _ <;> exact ⟨by omega, by omega, by omega, by omega⟩
  have hd12 := hdisj_ne h12'; have hd23 := hdisj_ne h23'; have hd13 := hdisj_ne h13'
  have hd1 : a₁₂ ≠ a₂₃ := hne hd12.2.1; have hd2 : a₁₂ ≠ a₁₃ := hne hp1
  have hd3 : a₂₃ ≠ a₁₃ := hne hd12.2.2.2.symm; have hdp1 : a'₁₂ ≠ a'₂₃ := hne hd12.2.2.1
  have hdp2 : a'₁₂ ≠ a'₁₃ := hne hp1.symm; have hdp3 : a'₂₃ ≠ a'₁₃ := hne hd12.1.symm
  -- Step 1: Every spectator `b ∈ D₀` has identical inner endpoint count before and after `Ω₃`.
  have hmem : ∀ b ∈ D₀,
      innerEndpointCount b (insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀))) =
        innerEndpointCount b (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀))) := fun b hb ↦ by
    rw [innerEndpointCount_def, innerEndpointCount_def,
      sum_erase_insert3 hdp1 hdp2 hdp3 hap12 hap23 hap13 hb,
      sum_erase_insert3 hd1 hd2 hd3 ha12 ha23 ha13 hb]
    obtain ⟨hav1, hav2, hav3⟩ := hav b hb
    simp only [innerContrib_def, a'₁₂, a₁₂, a'₂₃, a₂₃, a'₁₃, a₁₃,
      innerPointIndicator_eq_of_avoidsSegment hav1, innerPointIndicator_eq_of_avoidsSegment hav2,
      innerPointIndicator_eq_of_avoidsSegment hav3]
  -- Step 2: Each moving arrow matches its primed partner in inner endpoint parity.
  have ha13_1 := disjointSegments_endpoint_avoids h13'
  have ha23_1 := disjointSegments_endpoint_avoids h23'
  have ha12_qp := disjointSegments_endpoint_avoids h12'.symm.swap_left
  have ha13_qp := disjointSegments_endpoint_avoids h13'.symm.swap_left
  have ha12_qp' := disjointSegments_endpoint_avoids h12'.swap_left
  have ha23_symm := disjointSegments_endpoint_avoids h23'.symm
  have h12par : Even (innerEndpointCount a'₁₂ (insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀)))) ↔
      Even (innerEndpointCount a₁₂ (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀)))) := by
    rw [innerEndpointCount_def, innerEndpointCount_def,
      Finset.erase_insert (notMem_insert2 hdp1 hdp2 hap12),
      Finset.erase_insert (notMem_insert2 hd1 hd2 ha12),
      Finset.sum_insert (notMem_insert1 hdp3 hap23), Finset.sum_insert hap13,
      Finset.sum_insert (notMem_insert1 hd3 ha23), Finset.sum_insert ha13,
      Nat.even_iff, Nat.even_iff]
    have hpe := omega3_pair_even (s := s₁₂) h12' ha13_1.1 ha23_1.1 ha13_1.2 ha23_1.2
      fun b hb ↦ ⟨(hav b hb).1, (hav b hb).2.1⟩
    dsimp [innerContrib_def, a'₁₂, a₁₂, a'₂₃, a₂₃, a'₁₃, a₁₃] at hpe ⊢
    omega
  have h23par : Even (innerEndpointCount a'₂₃ (insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀)))) ↔
      Even (innerEndpointCount a₂₃ (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀)))) := by
    rw [Finset.insert_comm a'₁₂ a'₂₃, Finset.insert_comm a₁₂ a₂₃, innerEndpointCount_def,
      innerEndpointCount_def, Finset.erase_insert (notMem_insert2 hdp1.symm hdp3 hap23),
      Finset.erase_insert (notMem_insert2 hd1.symm hd3 ha23),
      Finset.sum_insert (notMem_insert1 hdp2 hap12), Finset.sum_insert hap13,
      Finset.sum_insert (notMem_insert1 hd2 ha12), Finset.sum_insert ha13,
      Nat.even_iff, Nat.even_iff]
    have hpe := omega3_pair_even (s := s₂₃) h23'.swap_left.swap_right
      ha12_qp.1 ha13_qp.1 ha12_qp.2 ha13_qp.2
      fun b hb ↦ ⟨(hav b hb).2.1.swap, (hav b hb).2.2.swap⟩
    dsimp [innerContrib_def, a'₁₂, a₁₂, a'₂₃, a₂₃, a'₁₃, a₁₃] at hpe ⊢
    omega
  have h13par : Even (innerEndpointCount a'₁₃ (insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀)))) ↔
      Even (innerEndpointCount a₁₃ (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀)))) := by
    rw [Finset.insert_comm a'₂₃ a'₁₃, Finset.insert_comm a'₁₂ a'₁₃,
      Finset.insert_comm a₂₃ a₁₃, Finset.insert_comm a₁₂ a₁₃,
      innerEndpointCount_def, innerEndpointCount_def,
      Finset.erase_insert (notMem_insert2 hdp2.symm hdp3.symm hap13),
      Finset.erase_insert (notMem_insert2 hd2.symm hd3.symm ha13),
      Finset.sum_insert (notMem_insert1 hdp1 hap12), Finset.sum_insert hap23,
      Finset.sum_insert (notMem_insert1 hd1 ha12), Finset.sum_insert ha23,
      Nat.even_iff, Nat.even_iff]
    have hpe := omega3_pair_even (s := s₁₃) h13'.swap_left
      ha12_qp'.1 ha23_symm.1 ha12_qp'.2 ha23_symm.2
      fun b hb ↦ ⟨(hav b hb).1.swap, (hav b hb).2.2⟩
    dsimp [innerContrib_def, a'₁₂, a₁₂, a'₂₃, a₂₃, a'₁₃, a₁₃] at hpe ⊢
    omega
  -- Step 3: The sum of the three moving inner endpoint counts is always even.
  have heven_sum :
      Even (innerEndpointCount a₁₂ (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀))) +
        innerEndpointCount a₂₃ (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀))) +
        innerEndpointCount a₁₃ (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀)))) := by
    rw [innerEndpointCount_def,
      Finset.erase_insert (notMem_insert2 hd1 hd2 ha12),
      Finset.sum_insert (notMem_insert1 hd3 ha23), Finset.sum_insert ha13,
      Finset.insert_comm a₁₂ a₂₃, innerEndpointCount_def,
      Finset.erase_insert (notMem_insert2 hd1.symm hd3 ha23),
      Finset.sum_insert (notMem_insert1 hd2 ha12), Finset.sum_insert ha13,
      Finset.insert_comm a₁₂ a₁₃, Finset.insert_comm a₂₃ a₁₃,
      innerEndpointCount_def,
      Finset.erase_insert (notMem_insert2 hd3.symm hd2.symm ha13),
      Finset.sum_insert (notMem_insert1 hd1.symm ha23), Finset.sum_insert ha12]
    have hd_12_23 : a₁₂.DisjointEndpoints a₂₃ := by
      simp [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
        GaussArrow.headEndpoint_def, a₁₂, a₂₃, hd12.2.1, hd13.2.1, hp2, hd23.2.1]
    have hd_12_13 : a₁₂.DisjointEndpoints a₁₃ := by
      simp [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
        GaussArrow.headEndpoint_def, a₁₂, a₁₃, hp1, hd13.1, hd12.2.2.1.symm, hd23.1]
    have hd_23_13 : a₂₃.DisjointEndpoints a₁₃ := by
      simp [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
        GaussArrow.headEndpoint_def, a₂₃, a₁₃, hd12.2.2.2.symm, hd23.2.2.1,
        hd13.2.2.2.symm, hp3.symm]
    have hc1 := even_innerContrib_add_comm hd_12_23
    have hc2 := even_innerContrib_add_comm hd_12_13
    have hc3 := even_innerContrib_add_comm hd_23_13
    have hD0 : Even (∑ b ∈ D₀, (innerContrib a₁₂ b + innerContrib a₂₃ b + innerContrib a₁₃ b)) := by
      refine Finset.sum_induction _ Even (fun _ _ x y ↦ x.add y) Even.zero fun b hb ↦ ?_
      obtain ⟨hb1, hb2, hb3⟩ := hav b hb
      obtain ⟨ht1, hh1⟩ := avoidsSegment_pos hb1
      obtain ⟨ht2, hh2⟩ := avoidsSegment_pos hb2
      obtain ⟨ht3, hh3⟩ := avoidsSegment_pos hb3
      have hx (r : ℕ) (h1 : r < min p₁ q₁ ∨ max p₁ q₁ < r)
          (h2 : r < min p₂ q₂ ∨ max p₂ q₂ < r) (h3 : r < min p₃ q₃ ∨ max p₃ q₃ < r) :
          Even (innerPointIndicator a₁₂ 0 r + innerPointIndicator a₂₃ 0 r +
            innerPointIndicator a₁₃ 0 r) := by
        have e1 := innerIndicator_eq_xor h12' h1 h2 s₁₂
        have e2 : innerPointIndicator a₂₃ 0 r =
            if decide (max p₂ q₂ < r) ≠ decide (max p₃ q₃ < r) then 1 else 0 := by
          simpa [a₂₃, min_comm q₂ p₂, max_comm q₂ p₂, min_comm q₃ p₃, max_comm q₃ p₃] using
            innerIndicator_eq_xor h23'.swap_left.swap_right
              (by simpa [min_comm, max_comm] using h2)
              (by simpa [min_comm, max_comm] using h3) s₂₃
        have e3 : innerPointIndicator a₁₃ 0 r =
            if decide (max p₁ q₁ < r) ≠ decide (max p₃ q₃ < r) then 1 else 0 := by
          simpa [a₁₃, min_comm q₁ p₁, max_comm q₁ p₁] using
            innerIndicator_eq_xor h13'.swap_left (by simpa [min_comm, max_comm] using h1) h3 s₁₃
        rw [show innerPointIndicator a₁₂ 0 r = _ from e1, e2, e3]
        cases decide (max p₁ q₁ < r) <;> cases decide (max p₂ q₂ < r) <;>
          cases decide (max p₃ q₃ < r) <;> decide
      have hxt := hx b.tailPos ht1 ht2 ht3
      have hxh := hx b.headPos hh1 hh2 hh3
      simp only [innerContrib_def, Fin.eq_zero b.tailComp, Fin.eq_zero b.headComp]
      rw [show innerPointIndicator a₁₂ 0 b.tailPos + innerPointIndicator a₁₂ 0 b.headPos +
          (innerPointIndicator a₂₃ 0 b.tailPos + innerPointIndicator a₂₃ 0 b.headPos) +
          (innerPointIndicator a₁₃ 0 b.tailPos + innerPointIndicator a₁₃ 0 b.headPos) =
          (innerPointIndicator a₁₂ 0 b.tailPos + innerPointIndicator a₂₃ 0 b.tailPos +
            innerPointIndicator a₁₃ 0 b.tailPos) +
          (innerPointIndicator a₁₂ 0 b.headPos + innerPointIndicator a₂₃ 0 b.headPos +
            innerPointIndicator a₁₃ 0 b.headPos) by ring]
      exact hxt.add hxh
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hD0
    have hsum_eq :
        innerContrib a₁₂ a₂₃ + (innerContrib a₁₂ a₁₃ + ∑ x ∈ D₀, innerContrib a₁₂ x) +
          (innerContrib a₂₃ a₁₂ + (innerContrib a₂₃ a₁₃ + ∑ x ∈ D₀, innerContrib a₂₃ x)) +
          (innerContrib a₁₃ a₂₃ + (innerContrib a₁₃ a₁₂ + ∑ x ∈ D₀, innerContrib a₁₃ x)) =
        (innerContrib a₁₂ a₂₃ + innerContrib a₂₃ a₁₂) +
          (innerContrib a₁₂ a₁₃ + innerContrib a₁₃ a₁₂) +
          (innerContrib a₂₃ a₁₃ + innerContrib a₁₃ a₂₃) +
          (∑ b ∈ D₀, innerContrib a₁₂ b + ∑ b ∈ D₀, innerContrib a₂₃ b +
            ∑ b ∈ D₀, innerContrib a₁₃ b) := by ring
    rw [hsum_eq]
    exact ((hc1.add hc2).add hc3).add hD0
  -- Step 4: Case split on which moving crossings survive in `P(D)` and `P(D')`.
  let D1 := insert a₁₂ (insert a₂₃ (insert a₁₃ D₀))
  let D2 := insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀))
  let P₀ : GaussDiagram 1 := D₀.filter fun b ↦ Even (innerEndpointCount b D1)
  have hP0_sub : ∀ b ∈ P₀, b ∈ D₀ := fun _ hb ↦ (Finset.mem_filter.mp hb).1
  have hP0_eq : (D₀.filter fun b ↦ Even (innerEndpointCount b D2)) = P₀ := by
    ext b
    simp only [Finset.mem_filter, P₀, and_congr_right_iff]
    exact fun hb ↦ by rw [hmem b hb]
  by_cases e12 : Even (innerEndpointCount a₁₂ D1) <;>
    by_cases e23 : Even (innerEndpointCount a₂₃ D1) <;>
    by_cases e13 : Even (innerEndpointCount a₁₃ D1)
  · dsimp only [D1] at e12 e23 e13
    have hL : manturovParityProjection D1 = insert a₁₂ (insert a₂₃ (insert a₁₃ P₀)) := by
      ext x
      simp only [mem_manturovParityProjection, Finset.mem_insert, Finset.mem_filter, D1, P₀]
      rcases eq_or_ne x a₁₂ with rfl | h1
      · simp [e12]
      · rcases eq_or_ne x a₂₃ with rfl | h2
        · simp [e23]
        · rcases eq_or_ne x a₁₃ with rfl | h3
          · simp [e13]
          · simp [h1, h2, h3]
    have hR : manturovParityProjection D2 = insert a'₁₂ (insert a'₂₃ (insert a'₁₃ P₀)) := by
      ext x
      simp only [mem_manturovParityProjection, Finset.mem_insert, Finset.mem_filter, D2, P₀]
      rcases eq_or_ne x a'₁₂ with rfl | h1
      · simp [h12par, e12]
      · rcases eq_or_ne x a'₂₃ with rfl | h2
        · simp [h23par, e23]
        · rcases eq_or_ne x a'₁₃ with rfl | h3
          · simp [h13par, e13]
          · simp only [h1, h2, h3, false_or, and_congr_right_iff]
            exact fun hx ↦ by rw [hmem x hx]
    rw [hL, hR]
    exact .ofBased (.omega3 ⟨P₀, 0, 0, 0, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃, rfl, rfl,
      fun hm ↦ ha12 (hP0_sub _ hm), fun hm ↦ ha23 (hP0_sub _ hm), fun hm ↦ ha13 (hP0_sub _ hm),
      fun hm ↦ hap12 (hP0_sub _ hm), fun hm ↦ hap23 (hP0_sub _ hm), fun hm ↦ hap13 (hP0_sub _ hm),
      hp1, hp2, hp3, h12, h23, h13, ‹_›, fun b hb ↦ hav b (hP0_sub b hb)⟩)
  · exfalso; dsimp only [D1] at e12 e23 e13; rw [Nat.even_iff] at e12 e23 e13 heven_sum; omega
  · exfalso; dsimp only [D1] at e12 e23 e13; rw [Nat.even_iff] at e12 e23 e13 heven_sum; omega
  · have hL := manturovParityProjection_insert3_single rfl e12 e23 e13
    have hR := manturovParityProjection_insert3_single rfl
      (h12par.mpr e12) (fun h ↦ e23 (h23par.mp h)) (fun h ↦ e13 (h13par.mp h))
    rw [hL, hR, hP0_eq]
    exact .ofBased (gaussReidemeisterEquiv_insert_shiftSegs P₀ s₁₂ h12'
      fun b hb ↦ ⟨(hav b (hP0_sub b hb)).1, (hav b (hP0_sub b hb)).2.1⟩)
  · exfalso; dsimp only [D1] at e12 e23 e13; rw [Nat.even_iff] at e12 e23 e13 heven_sum; omega
  · have hD1' : D1 = insert a₂₃ (insert a₁₂ (insert a₁₃ D₀)) := Finset.insert_comm a₁₂ a₂₃ _
    have hD2' : D2 = insert a'₂₃ (insert a'₁₂ (insert a'₁₃ D₀)) := Finset.insert_comm a'₁₂ a'₂₃ _
    have hL := manturovParityProjection_insert3_single hD1' e23 e12 e13
    have hR := manturovParityProjection_insert3_single hD2'
      (h23par.mpr e23) (fun h ↦ e12 (h12par.mp h)) (fun h ↦ e13 (h13par.mp h))
    rw [hL, hR, hP0_eq]
    exact .ofBased (gaussReidemeisterEquiv_insert_shiftSegs P₀ s₂₃ h23'.swap_left.swap_right
      fun b hb ↦ ⟨(hav b (hP0_sub b hb)).2.1.swap, (hav b (hP0_sub b hb)).2.2.swap⟩)
  · have hD1' : D1 = insert a₁₃ (insert a₁₂ (insert a₂₃ D₀)) := by
      simp only [D1, Finset.insert_comm a₂₃ a₁₃, Finset.insert_comm a₁₂ a₁₃]
    have hD2' : D2 = insert a'₁₃ (insert a'₁₂ (insert a'₂₃ D₀)) := by
      simp only [D2, Finset.insert_comm a'₂₃ a'₁₃, Finset.insert_comm a'₁₂ a'₁₃]
    have hL := manturovParityProjection_insert3_single hD1' e13 e12 e23
    have hR := manturovParityProjection_insert3_single hD2'
      (h13par.mpr e13) (fun h ↦ e12 (h12par.mp h)) (fun h ↦ e23 (h23par.mp h))
    rw [hL, hR, hP0_eq]
    exact .ofBased (gaussReidemeisterEquiv_insert_shiftSegs P₀ s₁₃ h13'.swap_left
      fun b hb ↦ ⟨(hav b (hP0_sub b hb)).1.swap, (hav b (hP0_sub b hb)).2.2⟩)
  · exfalso; dsimp only [D1] at e12 e23 e13; rw [Nat.even_iff] at e12 e23 e13 heven_sum; omega

private lemma manturovParityProjection_cyclicShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (h : AdmitsCyclicShift 0 pMin pMax D) :
    ClosedCircleReidemeisterEquiv (manturovParityProjection D)
      (manturovParityProjection (cyclicBasepointShift 0 pMin pMax D)) := by
  have hadm := (admitsCyclicShift_iff (0 : Fin 1) pMin pMax D).mp h
  let f := cyclicShiftCoord (0 : Fin 1) pMin pMax
  -- Step 1: Verify well-formedness and cyclic shift admissibility on `P(D)` and shifted `D`.
  have hwfP : (manturovParityProjection D).IsWellFormed :=
    (GaussDiagram.isWellFormed_iff _).mpr
      ⟨fun a ha ↦ hadm.1.isNonDegenerate (mem_manturovParityProjection.mp ha).1,
        fun a ha b hb hab ↦ hadm.1.disjointEndpoints_of_mem_erase
          (mem_manturovParityProjection.mp ha).1
          (Finset.mem_erase.mpr ⟨hab.symm, (mem_manturovParityProjection.mp hb).1⟩)⟩
  have hadmP : AdmitsCyclicShift 0 pMin pMax (manturovParityProjection D) :=
    (admitsCyclicShift_iff 0 pMin pMax _).mpr
      ⟨hwfP, hadm.2.1, fun a ha ↦ hadm.2.2 a (mem_manturovParityProjection.mp ha).1⟩
  have hwfSh : (cyclicBasepointShift 0 pMin pMax D).IsWellFormed := by
    rw [GaussDiagram.isWellFormed_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [cyclicBasepointShift_def, reparamDiagram_def, Finset.mem_image] at hx
      rcases hx with ⟨a, ha, rfl⟩
      have ha' := hadm.2.2 a ha
      have hnd := (GaussArrow.isNonDegenerate_iff a).mp (hadm.1.isNonDegenerate ha)
      simp only [GaussArrow.isNonDegenerate_iff, GaussArrow.tailEndpoint_def,
        GaussArrow.headEndpoint_def, GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
        Fin.eq_zero]
      intro hEq
      have hpos : a.tailPos = a.headPos := cyclicShiftCoord_injOn (ha'.1 (Fin.eq_zero _)).2
        (ha'.2 (Fin.eq_zero _)).2 (congrArg Prod.snd hEq)
      exact hnd (Prod.ext (by simp [Fin.eq_zero]) hpos)
    · intro x hx y hy hxy
      rw [cyclicBasepointShift_def, reparamDiagram_def, Finset.mem_image] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun e ↦ hxy (e ▸ rfl)
      have ha' := hadm.2.2 a ha; have hb' := hadm.2.2 b hb
      have hdisj := (GaussArrow.disjointEndpoints_iff a b).mp
        (hadm.1.disjointEndpoints_of_mem_erase ha (Finset.mem_erase.mpr ⟨hab.symm, hb⟩))
      simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, Fin.eq_zero, ne_eq,
        Prod.mk.injEq, true_and] at hdisj
      rw [GaussArrow.disjointEndpoints_iff]
      simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def,
        GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam, Fin.eq_zero, ne_eq,
        Prod.mk.injEq, true_and]
      exact ⟨fun e ↦ hdisj.1 (cyclicShiftCoord_injOn (ha'.1 (Fin.eq_zero _)).2
          (hb'.1 (Fin.eq_zero _)).2 e),
        fun e ↦ hdisj.2.1 (cyclicShiftCoord_injOn (ha'.1 (Fin.eq_zero _)).2
          (hb'.2 (Fin.eq_zero _)).2 e),
        fun e ↦ hdisj.2.2.1 (cyclicShiftCoord_injOn (ha'.2 (Fin.eq_zero _)).2
          (hb'.1 (Fin.eq_zero _)).2 e),
        fun e ↦ hdisj.2.2.2 (cyclicShiftCoord_injOn (ha'.2 (Fin.eq_zero _)).2
          (hb'.2 (Fin.eq_zero _)).2 e)⟩
  -- Step 2: Each arrow and its cyclic shift share the same inner endpoint parity via arrow index.
  have hodd {a : GaussArrow 1} (ha : a ∈ D) :
      Odd (innerEndpointCount a D) ↔
        Odd (innerEndpointCount (a.reparam f) (cyclicBasepointShift 0 pMin pMax D)) := by
    rw [← odd_gaussArrowIndex_iff_odd_innerEndpointCount hadm.1 ha,
      ← odd_gaussArrowIndex_iff_odd_innerEndpointCount hwfSh (by
        rw [cyclicBasepointShift_def, reparamDiagram_def]
        exact Finset.mem_image_of_mem _ ha),
      gaussArrowIndex_cyclicBasepointShift h ha]
  -- Step 3: Deduce that `manturovParityProjection` commutes with the cyclic shift.
  have heq : manturovParityProjection (cyclicBasepointShift 0 pMin pMax D) =
      cyclicBasepointShift 0 pMin pMax (manturovParityProjection D) := by
    ext x
    simp only [mem_manturovParityProjection, cyclicBasepointShift_def, reparamDiagram_def,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hev⟩
      rw [← Nat.not_odd_iff_even] at hev
      exact ⟨a, ⟨ha, Nat.not_odd_iff_even.mp fun ho ↦ hev ((hodd ha).mp ho)⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hev⟩, rfl⟩
      rw [← Nat.not_odd_iff_even] at hev
      exact ⟨⟨a, ha, rfl⟩, Nat.not_odd_iff_even.mp fun ho ↦ hev ((hodd ha).mpr ho)⟩
  rw [heq]
  exact .cyclicShift hadmP

private lemma manturovParityProjection_gaussEquiv {D D' : GaussDiagram 1}
    (h : GaussReidemeisterEquiv D D') :
    ClosedCircleReidemeisterEquiv (manturovParityProjection D)
      (manturovParityProjection D') := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | omega1 h1 => exact manturovParityProjection_omega1 h1
  | omega2 h2 => exact manturovParityProjection_omega2 h2
  | omega3 h3 => exact manturovParityProjection_omega3 h3
  | @reparam _ _ hf =>
    rw [manturovParityProjection_reparamDiagram (hf 0)]
    exact .ofBased (.reparam hf)

/-- Functoriality of Manturov's Gaussian-parity projection under closed-circle Reidemeister
equivalence on `1`-component virtual Gauss diagrams. -/
theorem manturovGaussianParity_projection_functorial {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') :
    ClosedCircleReidemeisterEquiv (manturovParityProjection D)
      (manturovParityProjection D') := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | ofBased hb => exact manturovParityProjection_gaussEquiv hb
  | cyclicShift hadm => exact manturovParityProjection_cyclicShift hadm

/-!
## 2. Virtual Trefoil and Four-Crossing All-Even Separation Theorems
-/

private lemma henrichChengIndexPoly_T_add_T_neg_sub_two_ne {D : GaussDiagram 1} {k : ℤ}
    (hk0 : k ≠ 0)
    (hpoly : henrichChengIndexPoly D = LaurentPolynomial.T k + LaurentPolynomial.T (-k) - 2) :
    henrichChengIndexPoly D ≠ 0 ∧
      ¬ClosedCircleReidemeisterEquiv D (mirrorDiagram D) ∧
      ∀ {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n), G.IsPlanar →
        ¬ClosedCircleReidemeisterEquiv D (ofBasedOrientedGaussCode G) := by
  have hne0 : henrichChengIndexPoly D ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff k) h0
    rw [hpoly] at hc
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_ofNat, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      LaurentPolynomial.T_apply, ↓reduceIte, Finsupp.single_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hc
    split_ifs at hc <;> omega
  have hchiral : ¬ClosedCircleReidemeisterEquiv D (mirrorDiagram D) := by
    refine not_closedCircleReidemeisterEquiv_mirrorDiagram_of_ne fun heq ↦ ?_
    have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff k) heq
    rw [hpoly] at hc
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_ofNat, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      LaurentPolynomial.T_apply, ↓reduceIte, Finsupp.single_apply, map_sub, map_add,
      LaurentPolynomial.invert_T, neg_neg, neg_sub, LaurentPolynomial.invert_apply,
      zero_eq_neg] at hc
    split_ifs at hc <;> omega
  have hnoncl : ∀ {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n), G.IsPlanar →
      ¬ClosedCircleReidemeisterEquiv D (ofBasedOrientedGaussCode G) := by
    intro _ G hG heq
    exact hne0 ((henrichChengIndexPoly_eq_of_closedCircleReidemeisterEquiv heq).trans
      (henrichChengIndexPoly_ofBasedOrientedGaussCode_eq_zero_of_isPlanar hG))
  exact ⟨hne0, hchiral, hnoncl⟩

/-- Invariants and non-classicality on the virtual trefoil diagram `virtualTrefoilDiagram`: it is
well-formed, has Kauffman odd writhe `2`, affine index polynomial `t + t⁻¹ - 2 ≠ 0`, trivial
Manturov parity projection `∅`, is chiral (not equivalent to its mirror image), and is non-classical
(not equivalent to any planar based oriented Gauss code). -/
theorem virtualTrefoilDiagram_oddWrithe_indexPoly_nonClassical :
    virtualTrefoilDiagram.IsWellFormed ∧
      kauffmanOddWrithe virtualTrefoilDiagram = 2 ∧
      henrichChengIndexPoly virtualTrefoilDiagram =
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 ∧
      henrichChengIndexPoly virtualTrefoilDiagram ≠ 0 ∧
      manturovParityProjection virtualTrefoilDiagram = ∅ ∧
      ¬ClosedCircleReidemeisterEquiv virtualTrefoilDiagram (mirrorDiagram virtualTrefoilDiagram) ∧
      ∀ {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n), G.IsPlanar →
        ¬ClosedCircleReidemeisterEquiv virtualTrefoilDiagram (ofBasedOrientedGaussCode G) := by
  -- Step 1: Evaluate odd writhe and the affine index polynomial on `virtualTrefoilDiagram`.
  have hwf := isWellFormed_virtualTrefoilDiagram
  have hodd : kauffmanOddWrithe virtualTrefoilDiagram = 2 := by
    rw [kauffmanOddWrithe_eq_oddParityWrithe hwf, oddParityWrithe_virtualTrefoilDiagram]
  have hpoly : henrichChengIndexPoly virtualTrefoilDiagram =
      LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 := by
    have hv : virtualTrefoilDiagram = {⟨0, 0, 0, 2, true⟩, ⟨0, 1, 0, 3, true⟩} := by decide
    have ha1 : gaussArrowIndex virtualTrefoilDiagram ⟨0, 0, 0, 2, true⟩ = 1 := by
      simp only [gaussArrowIndex_def, arrowExitContrib_def, hv]
      decide
    have ha2 : gaussArrowIndex virtualTrefoilDiagram ⟨0, 1, 0, 3, true⟩ = -1 := by
      simp only [gaussArrowIndex_def, arrowExitContrib_def, hv]
      decide
    have hnot : (⟨0, 0, 0, 2, true⟩ : GaussArrow 1) ∉
        ({⟨0, 1, 0, 3, true⟩} : Finset (GaussArrow 1)) := by decide
    rw [henrichChengIndexPoly_def, hv, Finset.sum_insert hnot, Finset.sum_singleton, ← hv,
      ha1, ha2]
    simp only [GaussArrow.signInt_def, ↓reduceIte, Int.cast_one, one_mul, Int.reduceNeg]
    ring
  -- Step 2: Check triviality of `manturovParityProjection` and deduce chirality and non-planarity.
  have hproj : manturovParityProjection virtualTrefoilDiagram = ∅ := by
    ext x
    simp only [mem_manturovParityProjection, Finset.notMem_empty, iff_false, not_and]
    intro hx
    have hmem : ∀ a ∈ virtualTrefoilDiagram,
        a = ⟨0, 0, 0, 2, true⟩ ∨ a = ⟨0, 1, 0, 3, true⟩ := by decide
    rcases hmem x hx with rfl | rfl <;> decide
  obtain ⟨hne0, hchiral, hnoncl⟩ :=
    henrichChengIndexPoly_T_add_T_neg_sub_two_ne (k := 1) (by decide) hpoly
  exact ⟨hwf, hodd, hpoly, hne0, hproj, hchiral, hnoncl⟩

/-- Explicit `4`-crossing all-even virtual Gauss diagram whose Kauffman odd writhe vanishes and
which is fixed by Manturov's parity projection, yet is detected as chiral and non-classical by
`henrichChengIndexPoly`. -/
@[expose] def fourCrossingEvenNonClassicalDiagram : GaussDiagram 1 :=
  {⟨0, 0, 0, 3, true⟩, ⟨0, 1, 0, 6, true⟩, ⟨0, 5, 0, 2, false⟩, ⟨0, 4, 0, 7, true⟩}

/-- Unfolding lemma for `fourCrossingEvenNonClassicalDiagram`. -/
theorem fourCrossingEvenNonClassicalDiagram_def :
    fourCrossingEvenNonClassicalDiagram =
      {⟨0, 0, 0, 3, true⟩, ⟨0, 1, 0, 6, true⟩, ⟨0, 5, 0, 2, false⟩, ⟨0, 4, 0, 7, true⟩} := (rfl)

/-- Separation theorem showing that the affine index polynomial detects chirality and
non-classicality of `fourCrossingEvenNonClassicalDiagram`, even though Kauffman's odd writhe
vanishes and Manturov's parity projection fixes it. -/
theorem fourCrossingEvenNonClassicalDiagram_indexPoly_separation :
    fourCrossingEvenNonClassicalDiagram.IsWellFormed ∧
      IsAllEven fourCrossingEvenNonClassicalDiagram ∧
      kauffmanOddWrithe fourCrossingEvenNonClassicalDiagram = 0 ∧
      manturovParityProjection fourCrossingEvenNonClassicalDiagram =
        fourCrossingEvenNonClassicalDiagram ∧
      henrichChengIndexPoly fourCrossingEvenNonClassicalDiagram =
        LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) - 2 ∧
      henrichChengIndexPoly fourCrossingEvenNonClassicalDiagram ≠ 0 ∧
      ¬ClosedCircleReidemeisterEquiv fourCrossingEvenNonClassicalDiagram
        (mirrorDiagram fourCrossingEvenNonClassicalDiagram) ∧
      ∀ {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n), G.IsPlanar →
        ¬ClosedCircleReidemeisterEquiv fourCrossingEvenNonClassicalDiagram
          (ofBasedOrientedGaussCode G) := by
  -- Step 1: Verify well-formedness, evenness, vanishing odd writhe, and fixed parity projection.
  have hwf : fourCrossingEvenNonClassicalDiagram.IsWellFormed := by decide
  have heven : IsAllEven fourCrossingEvenNonClassicalDiagram := by
    intro a ha
    have : a = ⟨0, 0, 0, 3, true⟩ ∨ a = ⟨0, 1, 0, 6, true⟩ ∨
        a = ⟨0, 5, 0, 2, false⟩ ∨ a = ⟨0, 4, 0, 7, true⟩ := by
      simpa [fourCrossingEvenNonClassicalDiagram_def] using ha
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hodd : kauffmanOddWrithe fourCrossingEvenNonClassicalDiagram = 0 := by
    rw [kauffmanOddWrithe_eq_oddParityWrithe hwf, oddParityWrithe_def]
    exact Finset.sum_eq_zero fun a ha ↦ by
      rw [ite_eq_right_iff]
      intro ho
      exact absurd (heven a ha) (Nat.not_even_iff_odd.mpr ho)
  have hproj : manturovParityProjection fourCrossingEvenNonClassicalDiagram =
      fourCrossingEvenNonClassicalDiagram :=
    manturovParityProjection_eq_self_of_isAllEven heven
  -- Step 2: Evaluate `henrichChengIndexPoly` on the four crossings and deduce separation.
  have hpoly : henrichChengIndexPoly fourCrossingEvenNonClassicalDiagram =
      LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) - 2 := by
    have ha0 : gaussArrowIndex fourCrossingEvenNonClassicalDiagram ⟨0, 0, 0, 3, true⟩ = 2 := by
      simp only [gaussArrowIndex_def, arrowExitContrib_def, fourCrossingEvenNonClassicalDiagram_def]
      decide
    have ha1 : gaussArrowIndex fourCrossingEvenNonClassicalDiagram ⟨0, 1, 0, 6, true⟩ = 0 := by
      simp only [gaussArrowIndex_def, arrowExitContrib_def, fourCrossingEvenNonClassicalDiagram_def]
      decide
    have ha2 : gaussArrowIndex fourCrossingEvenNonClassicalDiagram ⟨0, 5, 0, 2, false⟩ = 0 := by
      simp only [gaussArrowIndex_def, arrowExitContrib_def, fourCrossingEvenNonClassicalDiagram_def]
      decide
    have ha3 : gaussArrowIndex fourCrossingEvenNonClassicalDiagram ⟨0, 4, 0, 7, true⟩ = -2 := by
      simp only [gaussArrowIndex_def, arrowExitContrib_def, fourCrossingEvenNonClassicalDiagram_def]
      decide
    rw [henrichChengIndexPoly_def, fourCrossingEvenNonClassicalDiagram_def,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      ← fourCrossingEvenNonClassicalDiagram_def, ha0, ha1, ha2, ha3]
    simp only [GaussArrow.signInt_def, ↓reduceIte, Int.cast_one, one_mul, LaurentPolynomial.T_zero,
      sub_self, mul_zero, Bool.false_eq_true, Int.reduceNeg, Int.cast_neg, zero_add]
    ring
  obtain ⟨hne0, hchiral, hnoncl⟩ :=
    henrichChengIndexPoly_T_add_T_neg_sub_two_ne (k := 2) (by decide) hpoly
  exact ⟨hwf, heven, hodd, hproj, hpoly, hne0, hchiral, hnoncl⟩

end PaperLib.KnotTheory.Virtual

end
