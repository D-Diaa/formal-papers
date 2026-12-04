/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.GaussCode.KnotoidIndex

/-!
# Operations and Symmetries of Knotoid Gauss Diagrams

This module establishes the transformation laws of knotoid Gauss diagram side partitions, degrees,
intersection indices, `k`-th degrees, and chord index functions (`degree`, `intersectionIndex`,
`gIndex`, `nthDegree`, `nthGIndex`) under:

* Vertical mirror image `D.verticalMirror` (`D.switchAll`);
* Orientation reversal `D.reverse`;
* Crossing relabeling `D.relabel e`;
* Single-crossing change `D.flipCrossing c₀`;
* Diagram concatenation / product `D.append E`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `TauCeti.BasedOrientedGaussCode.verticalMirror`: vertical mirror reflection reversing every chord
  direction and negating every crossing sign.
* `TauCeti.BasedOrientedGaussCode.flipCrossing`: single-crossing change reversing the over/under
  strand assignment and crossing sign at a chosen crossing `c₀`.

## Main results

* `TauCeti.BasedOrientedGaussCode.degree_verticalMirror`,
  `TauCeti.BasedOrientedGaussCode.intersectionIndex_verticalMirror`,
  `TauCeti.BasedOrientedGaussCode.gIndex_verticalMirror`: transformation laws under vertical
  mirror reflection.
* `TauCeti.BasedOrientedGaussCode.degree_reverse`,
  `TauCeti.BasedOrientedGaussCode.intersectionIndex_reverse`,
  `TauCeti.BasedOrientedGaussCode.gIndex_reverse`: transformation laws under orientation reversal.
* `TauCeti.BasedOrientedGaussCode.chordDegree_relabel`,
  `TauCeti.BasedOrientedGaussCode.intersectionIndex_relabel`,
  `TauCeti.BasedOrientedGaussCode.gIndex_relabel`,
  `TauCeti.BasedOrientedGaussCode.nthDegree_relabel`,
  `TauCeti.BasedOrientedGaussCode.nthGIndex_relabel`: invariance and transport under crossing
  relabeling.
* `TauCeti.BasedOrientedGaussCode.degree_flipCrossing`,
  `TauCeti.BasedOrientedGaussCode.intersectionIndex_flipCrossing_self`,
  `TauCeti.BasedOrientedGaussCode.intersectionIndex_flipCrossing_ne`,
  `TauCeti.BasedOrientedGaussCode.gIndex_flipCrossing_ne`: transformation laws under a
  single-crossing change.
* `TauCeti.BasedOrientedGaussCode.degree_append_castAdd`,
  `TauCeti.BasedOrientedGaussCode.degree_append_natAdd`,
  `TauCeti.BasedOrientedGaussCode.intersectionIndex_append_castAdd`,
  `TauCeti.BasedOrientedGaussCode.intersectionIndex_append_natAdd`,
  `TauCeti.BasedOrientedGaussCode.gIndex_append_castAdd`,
  `TauCeti.BasedOrientedGaussCode.gIndex_append_natAdd`: restriction laws under diagram
  concatenation (`append`).

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Chapter 1, ISBN 0-387-98254-X.
* G. Burde and H. Zieschang, *Knots* (2003), De Gruyter Studies in Mathematics 5, Chapters 1 and 2,
  ISBN 3-11-017005-1.
* V. Turaev, *Knotoids*, Osaka J. Math. 49 (2012), no. 1, 195–223.
* N. Gügümcü and L. H. Kauffman, *New invariants of knotoids*, European J. Combin. 65 (2017),
  186–229.

## Tags

knotoid, Gauss diagram, chord degree, intersection index, index function, crossing change
-/

public section

namespace TauCeti.BasedOrientedGaussCode

open scoped BigOperators
open KnotTheory.GaussCode

variable {n : ℕ}

section Operations

variable (D : BasedOrientedGaussCode n)

private lemma isLeadLeft_eq_not_of_lt_iff {D₁ D₂ : BasedOrientedGaussCode n} {c₁ c₂ : Fin n}
    (hlt : D₁.overVisit c₁ < D₁.underVisit c₁ ↔ D₂.underVisit c₂ < D₂.overVisit c₂) :
    D₁.isLeadLeft c₁ = !D₂.isLeadLeft c₂ := by
  rw [Bool.eq_iff_iff, isLeadLeft_eq_true_iff, hlt]
  cases hl : D₂.isLeadLeft c₂
  · simp [(D₂.isLeadLeft_eq_false_iff c₂).mp hl]
  · simp [((D₂.isLeadLeft_eq_true_iff c₂).mp hl).asymm]

/-! #### Vertical Mirror Image (`D.verticalMirror`) -/

/-- The vertical mirror image of a knotoid Gauss diagram: obtained by reversing the direction of
every chord and negating every crossing sign (`D.switchAll`). -/
def verticalMirror : BasedOrientedGaussCode n :=
  D.switchAll

/-- Definitional characterization of `verticalMirror` as global strand switching `D.switchAll`. -/
theorem verticalMirror_def : D.verticalMirror = D.switchAll := by
  rfl

/-- Vertical mirror reflection preserves the crossing-label sequence `visit`. -/
@[simp]
theorem visit_verticalMirror : D.verticalMirror.visit = D.visit := by
  simp [verticalMirror]

/-- Vertical mirror reflection negates the over/under flag at every visit. -/
@[simp]
theorem over_verticalMirror (i : Fin (2 * n)) :
    D.verticalMirror.over i = !D.over i := by
  simp [verticalMirror]

/-- Vertical mirror reflection negates the sign of every crossing. -/
@[simp]
theorem sign_verticalMirror (c : Fin n) :
    D.verticalMirror.sign c = -D.sign c := by
  simp [verticalMirror]

/-- Vertical mirror reflection preserves the visit partner matching. -/
@[simp]
theorem partner_verticalMirror : D.verticalMirror.partner = D.partner := by
  simp [verticalMirror]

/-- The over-visit of `c` in `D.verticalMirror` is the under-visit of `c` in `D`. -/
@[simp]
theorem overVisit_verticalMirror (c : Fin n) :
    D.verticalMirror.overVisit c = D.underVisit c := by
  simp [verticalMirror]

/-- The under-visit of `c` in `D.verticalMirror` is the over-visit of `c` in `D`. -/
@[simp]
theorem underVisit_verticalMirror (c : Fin n) :
    D.verticalMirror.underVisit c = D.overVisit c := by
  simp [verticalMirror]

/-- Vertical mirror reflection preserves the first visit position of every chord. -/
@[simp]
theorem firstVisit_verticalMirror (c : Fin n) :
    D.verticalMirror.firstVisit c = D.firstVisit c := by
  simp [verticalMirror]

/-- Vertical mirror reflection preserves the second visit position of every chord. -/
@[simp]
theorem secondVisit_verticalMirror (c : Fin n) :
    D.verticalMirror.secondVisit c = D.secondVisit c := by
  simp [verticalMirror, secondVisit_def, max_comm]

/-- Vertical mirror reflection is an involution. -/
@[simp]
theorem verticalMirror_verticalMirror : D.verticalMirror.verticalMirror = D := by
  simp [verticalMirror]

/-- Vertical mirror reflection preserves interior visit membership for every chord. -/
@[simp]
theorem inInterior_verticalMirror (c : Fin n) (x : Fin (2 * n)) :
    D.verticalMirror.inInterior c x ↔ D.inInterior c x := by
  simp [inInterior_def]

/-- Vertical mirror reflection preserves exterior visit membership for every chord. -/
@[simp]
theorem inExterior_verticalMirror (c : Fin n) (x : Fin (2 * n)) :
    D.verticalMirror.inExterior c x ↔ D.inExterior c x := by
  simp [inExterior_def]

/-- Vertical mirror reflection toggles whether the lead side of `c` lies on the left. -/
@[simp]
theorem isLeadLeft_verticalMirror (c : Fin n) :
    D.verticalMirror.isLeadLeft c = !D.isLeadLeft c :=
  isLeadLeft_eq_not_of_lt_iff (by simp)

/-- Vertical mirror reflection exchanges chords pointing into the lead side with chords pointing
out of the lead side. -/
@[simp]
theorem pointsIntoLead_verticalMirror (c e : Fin n) :
    D.verticalMirror.pointsIntoLead c e ↔ D.pointsOutOfLead c e := by
  simp [pointsIntoLead_def, pointsOutOfLead_def, and_comm]

/-- Vertical mirror reflection exchanges chords pointing out of the lead side with chords pointing
into the lead side. -/
@[simp]
theorem pointsOutOfLead_verticalMirror (c e : Fin n) :
    D.verticalMirror.pointsOutOfLead c e ↔ D.pointsIntoLead c e := by
  simp [pointsIntoLead_def, pointsOutOfLead_def, and_comm]

/-- Vertical mirror reflection preserves right-pointing chord membership. -/
@[simp]
theorem pointsRight_verticalMirror (c e : Fin n) :
    D.verticalMirror.pointsRight c e ↔ D.pointsRight c e := by
  rw [pointsRight_def, pointsRight_def, isLeadLeft_verticalMirror,
    pointsIntoLead_verticalMirror, pointsOutOfLead_verticalMirror]
  cases D.isLeadLeft c <;> simp

/-- Vertical mirror reflection preserves left-pointing chord membership. -/
@[simp]
theorem pointsLeft_verticalMirror (c e : Fin n) :
    D.verticalMirror.pointsLeft c e ↔ D.pointsLeft c e := by
  rw [pointsLeft_def, pointsLeft_def, isLeadLeft_verticalMirror,
    pointsIntoLead_verticalMirror, pointsOutOfLead_verticalMirror]
  cases D.isLeadLeft c <;> simp

private lemma rightFinset_verticalMirror (c : Fin n) :
    D.verticalMirror.rightFinset c = D.rightFinset c := by
  ext e
  simp

private lemma leftFinset_verticalMirror (c : Fin n) :
    D.verticalMirror.leftFinset c = D.leftFinset c := by
  ext e
  simp

/-- Degree transformation under vertical mirror image: `d_{D^*}(c) = -d_D(c)`. -/
@[simp]
theorem degree_verticalMirror (c : Fin n) :
    D.verticalMirror.degree c = -D.degree c := by
  rw [degree_eq_sum_sign, degree_eq_sum_sign, rightFinset_verticalMirror,
    leftFinset_verticalMirror]
  simp only [sign_verticalMirror, Units.val_neg, Finset.sum_neg_distrib]
  ring

/-- Vertical mirror reflection preserves the modulus `|d(c)|` of every chord degree. -/
theorem natAbs_degree_verticalMirror (c : Fin n) :
    (D.degree c).natAbs = (D.verticalMirror.degree c).natAbs := by
  rw [D.degree_verticalMirror, Int.natAbs_neg]

/-- Intersection index transformation under vertical mirror image: `i_{D^*}(c) = i_D(c)`. -/
@[simp]
theorem intersectionIndex_verticalMirror (c : Fin n) :
    D.verticalMirror.intersectionIndex c = D.intersectionIndex c := by
  rw [intersectionIndex_def, intersectionIndex_def]
  have hr : D.verticalMirror.leadOutFinset c = D.leadInFinset c := by
    ext e
    simp
  have hl : D.verticalMirror.leadInFinset c = D.leadOutFinset c := by
    ext e
    simp
  rw [hr, hl]
  simp only [sign_verticalMirror, Units.val_neg, Finset.sum_neg_distrib]
  ring

/-- Index function `g_c` under vertical mirror image: `g_{c, D^*}(v) = -g_{c, D}(v⁻¹)`. -/
theorem gIndex_verticalMirror (c : Fin n) :
    D.verticalMirror.gIndex c =
      phaseRingCast (D.natAbs_degree_verticalMirror c) (-phaseRingInvEquiv _ (D.gIndex c)) := by
  rw [gIndex_def, gIndex_def, rightFinset_verticalMirror, leftFinset_verticalMirror]
  simp only [map_neg, map_sub, map_sum, map_zsmul, phaseRingInvEquiv_phaseVar,
    phaseRingCast_phaseVar, sign_verticalMirror, Units.val_neg, degree_verticalMirror, neg_smul,
    Finset.sum_neg_distrib, neg_neg]
  ring

/-! #### Orientation Reversal (`D.reverse`) -/

/-- Orientation reversal maps the first visit of `c` to the order-reversed second visit. -/
@[simp]
theorem firstVisit_reverse (c : Fin n) :
    D.reverse.firstVisit c = Fin.rev (D.secondVisit c) := by
  apply Fin.ext
  simp only [firstVisit_def, overVisit_reverse, underVisit_reverse, secondVisit_def,
    Fin.val_min, Fin.val_max, Fin.val_rev]
  omega

/-- Orientation reversal maps the second visit of `c` to the order-reversed first visit. -/
@[simp]
theorem secondVisit_reverse (c : Fin n) :
    D.reverse.secondVisit c = Fin.rev (D.firstVisit c) := by
  apply Fin.ext
  simp only [secondVisit_def, overVisit_reverse, underVisit_reverse, firstVisit_def,
    Fin.val_max, Fin.val_min, Fin.val_rev]
  omega

/-- Orientation reversal transports interior membership along `Fin.rev`. -/
@[simp]
theorem inInterior_reverse (c : Fin n) (x : Fin (2 * n)) :
    D.reverse.inInterior c x ↔ D.inInterior c (Fin.rev x) := by
  simp only [inInterior_def, firstVisit_reverse, secondVisit_reverse, Fin.rev_lt_iff,
    Fin.lt_rev_iff, and_comm]

/-- Orientation reversal transports exterior membership along `Fin.rev`. -/
@[simp]
theorem inExterior_reverse (c : Fin n) (x : Fin (2 * n)) :
    D.reverse.inExterior c x ↔ D.inExterior c (Fin.rev x) := by
  simp only [inExterior_def, firstVisit_reverse, secondVisit_reverse, Fin.lt_rev_iff,
    Fin.rev_lt_iff, or_comm]

/-- Orientation reversal toggles whether the lead side of `c` lies on the left. -/
@[simp]
theorem isLeadLeft_reverse (c : Fin n) :
    D.reverse.isLeadLeft c = !D.isLeadLeft c :=
  isLeadLeft_eq_not_of_lt_iff (by simp)

/-- Orientation reversal preserves chords pointing into the lead side. -/
@[simp]
theorem pointsIntoLead_reverse (c e : Fin n) :
    D.reverse.pointsIntoLead c e ↔ D.pointsIntoLead c e := by
  simp [pointsIntoLead_def]

/-- Orientation reversal preserves chords pointing out of the lead side. -/
@[simp]
theorem pointsOutOfLead_reverse (c e : Fin n) :
    D.reverse.pointsOutOfLead c e ↔ D.pointsOutOfLead c e := by
  simp [pointsOutOfLead_def]

/-- Orientation reversal exchanges right-pointing and left-pointing chords. -/
@[simp]
theorem pointsRight_reverse (c e : Fin n) :
    D.reverse.pointsRight c e ↔ D.pointsLeft c e := by
  rw [pointsRight_def, pointsLeft_def, isLeadLeft_reverse, pointsIntoLead_reverse,
    pointsOutOfLead_reverse]
  cases D.isLeadLeft c <;> simp

/-- Orientation reversal exchanges left-pointing and right-pointing chords. -/
@[simp]
theorem pointsLeft_reverse (c e : Fin n) :
    D.reverse.pointsLeft c e ↔ D.pointsRight c e := by
  rw [pointsLeft_def, pointsRight_def, isLeadLeft_reverse, pointsIntoLead_reverse,
    pointsOutOfLead_reverse]
  cases D.isLeadLeft c <;> simp

private lemma rightFinset_reverse (c : Fin n) :
    D.reverse.rightFinset c = D.leftFinset c := by
  ext e
  simp

private lemma leftFinset_reverse (c : Fin n) :
    D.reverse.leftFinset c = D.rightFinset c := by
  ext e
  simp

/-- Degree transformation under orientation reversal: `d_{-D}(c) = -d_D(c)`. -/
@[simp]
theorem degree_reverse (c : Fin n) : D.reverse.degree c = -D.degree c := by
  rw [degree_eq_sum_sign, degree_eq_sum_sign, rightFinset_reverse, leftFinset_reverse]
  simp only [sign_reverse]
  ring

/-- Orientation reversal preserves the modulus `|d(c)|` of every chord degree. -/
theorem natAbs_degree_reverse (c : Fin n) :
    (D.degree c).natAbs = (D.reverse.degree c).natAbs := by
  rw [D.degree_reverse, Int.natAbs_neg]

/-- Intersection index transformation under orientation reversal: `i_{-D}(c) = i_D(c)`. -/
@[simp]
theorem intersectionIndex_reverse (c : Fin n) :
    D.reverse.intersectionIndex c = D.intersectionIndex c := by
  rw [intersectionIndex_def, intersectionIndex_def]
  have hr : D.reverse.leadOutFinset c = D.leadOutFinset c := by
    ext e
    simp
  have hl : D.reverse.leadInFinset c = D.leadInFinset c := by
    ext e
    simp
  rw [hr, hl]
  simp

/-- Index function `g_c` under orientation reversal: `g_{c, -D}(v) = -g_{c, D}(v)`. -/
theorem gIndex_reverse (c : Fin n) :
    D.reverse.gIndex c =
      phaseRingCast (D.natAbs_degree_reverse c) (-D.gIndex c) := by
  rw [gIndex_def, gIndex_def, rightFinset_reverse, leftFinset_reverse]
  simp only [map_neg, map_sub, map_sum, map_zsmul, phaseRingCast_phaseVar, sign_reverse,
    degree_reverse, neg_neg]
  ring

/-! #### Crossing Relabeling -/

/-- Crossing relabeling by `e` transports interior visit membership along `e.symm`. -/
@[simp]
theorem inInterior_relabel (e : Equiv.Perm (Fin n)) (c : Fin n) (x : Fin (2 * n)) :
    (D.relabel e).inInterior c x ↔ D.inInterior (e.symm c) x := by
  simp [inInterior_def]

/-- Crossing relabeling by `e` transports exterior visit membership along `e.symm`. -/
@[simp]
theorem inExterior_relabel (e : Equiv.Perm (Fin n)) (c : Fin n) (x : Fin (2 * n)) :
    (D.relabel e).inExterior c x ↔ D.inExterior (e.symm c) x := by
  simp [inExterior_def]

/-- Crossing relabeling by `e` transports `isLeadLeft` along `e.symm`. -/
@[simp]
theorem isLeadLeft_relabel (e : Equiv.Perm (Fin n)) (c : Fin n) :
    (D.relabel e).isLeadLeft c = D.isLeadLeft (e.symm c) := by
  simp [isLeadLeft_def]

/-- Crossing relabeling by `e` transports `pointsIntoLead` along `e.symm`. -/
@[simp]
theorem pointsIntoLead_relabel (e : Equiv.Perm (Fin n)) (c d : Fin n) :
    (D.relabel e).pointsIntoLead c d ↔ D.pointsIntoLead (e.symm c) (e.symm d) := by
  simp [pointsIntoLead_def]

/-- Crossing relabeling by `e` transports `pointsOutOfLead` along `e.symm`. -/
@[simp]
theorem pointsOutOfLead_relabel (e : Equiv.Perm (Fin n)) (c d : Fin n) :
    (D.relabel e).pointsOutOfLead c d ↔ D.pointsOutOfLead (e.symm c) (e.symm d) := by
  simp [pointsOutOfLead_def]

/-- Crossing relabeling by `e` transports `pointsRight` along `e.symm`. -/
@[simp]
theorem pointsRight_relabel (e : Equiv.Perm (Fin n)) (c d : Fin n) :
    (D.relabel e).pointsRight c d ↔ D.pointsRight (e.symm c) (e.symm d) := by
  simp [pointsRight_def]

/-- Crossing relabeling by `e` transports `pointsLeft` along `e.symm`. -/
@[simp]
theorem pointsLeft_relabel (e : Equiv.Perm (Fin n)) (c d : Fin n) :
    (D.relabel e).pointsLeft c d ↔ D.pointsLeft (e.symm c) (e.symm d) := by
  simp [pointsLeft_def]

/-- Crossing relabeling by `e` transports chord degrees along `e.symm`. -/
@[simp]
theorem chordDegree_relabel (e : Equiv.Perm (Fin n)) (c : Fin n) :
    (D.relabel e).degree c = D.degree (e.symm c) := by
  rw [degree_eq_sum_sign, degree_eq_sum_sign]
  congr 1
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Crossing relabeling by `e` transports intersection indices along `e.symm`. -/
@[simp]
theorem intersectionIndex_relabel (e : Equiv.Perm (Fin n)) (c : Fin n) :
    (D.relabel e).intersectionIndex c = D.intersectionIndex (e.symm c) := by
  rw [intersectionIndex_def, intersectionIndex_def]
  congr 1
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Crossing relabeling by `e` transports the chord index function `g_c` along `e.symm` via
`phaseRingCast`. -/
theorem gIndex_relabel (e : Equiv.Perm (Fin n)) (c : Fin n) :
    (D.relabel e).gIndex c =
      phaseRingCast (congrArg Int.natAbs (D.chordDegree_relabel e c).symm)
        (D.gIndex (e.symm c)) := by
  rw [gIndex_def, gIndex_def]
  simp only [map_sub, map_sum, map_zsmul, phaseRingCast_phaseVar]
  congr 1
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Crossing relabeling by `e` transports the `k`-th degree `nthDegree` along `e.symm`. -/
@[simp]
theorem nthDegree_relabel (e : Equiv.Perm (Fin n)) (k : ℕ) (c : Fin n) :
    (D.relabel e).nthDegree k c = D.nthDegree k (e.symm c) := by
  rw [nthDegree_def, nthDegree_def]
  congr 1
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Crossing relabeling by `e` transports the `k`-th index function `nthGIndex` along `e.symm` via
`phaseRingCast`. -/
theorem nthGIndex_relabel (e : Equiv.Perm (Fin n)) (k : ℕ) (c : Fin n) :
    (D.relabel e).nthGIndex k c =
      phaseRingCast (congrArg Int.natAbs (D.chordDegree_relabel e c).symm)
        (D.nthGIndex k (e.symm c)) := by
  rw [nthGIndex_def, nthGIndex_def]
  simp only [map_sub, map_sum, map_zsmul, phaseRingCast_phaseVar]
  congr 1
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp
  · refine Finset.sum_nbij' (fun d ↦ e.symm d) (fun d ↦ e d) ?_ ?_ ?_ ?_ ?_ <;> simp

/-! #### Single-Crossing Change (`flipCrossing`) -/

/-- Change the crossing type (over/under and sign) at a single crossing `c₀ : Fin n`. -/
def flipCrossing (c₀ : Fin n) : BasedOrientedGaussCode n where
  visit := D.visit
  over := fun i ↦ if D.visit i = c₀ then !D.over i else D.over i
  sign := fun c ↦ if c = c₀ then -D.sign c else D.sign c
  partner := D.partner
  visit_eq_iff := D.visit_eq_iff
  over_partner := by
    intro i
    rw [D.visit_partner]
    split_ifs <;> simp [D.over_partner]

/-- Flipping a crossing preserves the crossing-label sequence `visit`. -/
@[simp]
theorem visit_flipCrossing (c₀ : Fin n) : (D.flipCrossing c₀).visit = D.visit := by
  rfl

/-- Flipping a crossing preserves the visit partner matching. -/
@[simp]
theorem partner_flipCrossing (c₀ : Fin n) : (D.flipCrossing c₀).partner = D.partner := by
  rfl

/-- Flipping crossing `c₀` negates the sign at `c₀` and fixes all other crossing signs. -/
@[simp]
theorem sign_flipCrossing (c₀ c : Fin n) :
    (D.flipCrossing c₀).sign c = if c = c₀ then -D.sign c else D.sign c := by
  rfl

/-- Flipping crossing `c₀` swaps `overVisit c₀` with `underVisit c₀` and fixes all other
over-visits. -/
@[simp]
theorem overVisit_flipCrossing (c₀ c : Fin n) :
    (D.flipCrossing c₀).overVisit c = if c = c₀ then D.underVisit c else D.overVisit c := by
  split_ifs with hc
  · subst hc
    exact (eq_overVisit_iff.mpr ⟨by simp, by simp [flipCrossing]⟩).symm
  · exact (eq_overVisit_iff.mpr ⟨by simp, by simp [flipCrossing, hc]⟩).symm

/-- Flipping crossing `c₀` swaps `underVisit c₀` with `overVisit c₀` and fixes all other
under-visits. -/
@[simp]
theorem underVisit_flipCrossing (c₀ c : Fin n) :
    (D.flipCrossing c₀).underVisit c = if c = c₀ then D.overVisit c else D.underVisit c := by
  split_ifs with hc
  · subst hc
    exact (eq_underVisit_iff.mpr ⟨by simp, by simp [flipCrossing]⟩).symm
  · exact (eq_underVisit_iff.mpr ⟨by simp, by simp [flipCrossing, hc]⟩).symm

/-- Flipping crossing `c₀` preserves the first visit position of every chord. -/
@[simp]
theorem firstVisit_flipCrossing (c₀ c : Fin n) :
    (D.flipCrossing c₀).firstVisit c = D.firstVisit c := by
  rw [firstVisit_def, firstVisit_def, overVisit_flipCrossing, underVisit_flipCrossing]
  split_ifs
  · exact min_comm _ _
  · rfl

/-- Flipping crossing `c₀` preserves the second visit position of every chord. -/
@[simp]
theorem secondVisit_flipCrossing (c₀ c : Fin n) :
    (D.flipCrossing c₀).secondVisit c = D.secondVisit c := by
  rw [secondVisit_def, secondVisit_def, overVisit_flipCrossing, underVisit_flipCrossing]
  split_ifs
  · exact max_comm _ _
  · rfl

/-- Flipping crossing `c₀` preserves interior visit membership for every chord. -/
@[simp]
theorem inInterior_flipCrossing (c₀ c : Fin n) (x : Fin (2 * n)) :
    (D.flipCrossing c₀).inInterior c x ↔ D.inInterior c x := by
  simp [inInterior_def]

/-- Flipping crossing `c₀` preserves exterior visit membership for every chord. -/
@[simp]
theorem inExterior_flipCrossing (c₀ c : Fin n) (x : Fin (2 * n)) :
    (D.flipCrossing c₀).inExterior c x ↔ D.inExterior c x := by
  simp [inExterior_def]

/-- Flipping crossing `c₀` toggles whether the lead side of `c₀` lies on the left. -/
@[simp]
theorem isLeadLeft_flipCrossing_self (c₀ : Fin n) :
    (D.flipCrossing c₀).isLeadLeft c₀ = !D.isLeadLeft c₀ :=
  isLeadLeft_eq_not_of_lt_iff (by simp)

/-- Flipping crossing `c₀` preserves `isLeadLeft` at every other crossing `c ≠ c₀`. -/
theorem isLeadLeft_flipCrossing_ne {c₀ c : Fin n} (hc : c ≠ c₀) :
    (D.flipCrossing c₀).isLeadLeft c = D.isLeadLeft c := by
  simp [isLeadLeft_def, hc]

private lemma pointsOutOfLead_flipCrossing_self (c₀ c : Fin n) :
    (D.flipCrossing c₀).pointsOutOfLead c c₀ ↔ D.pointsIntoLead c c₀ := by
  simp [pointsOutOfLead_def, pointsIntoLead_def, and_comm]

private lemma pointsIntoLead_flipCrossing_self (c₀ c : Fin n) :
    (D.flipCrossing c₀).pointsIntoLead c c₀ ↔ D.pointsOutOfLead c c₀ := by
  simp [pointsOutOfLead_def, pointsIntoLead_def, and_comm]

/-- Flipping crossing `c₀` preserves the intersection index of `c₀`. -/
@[simp]
theorem intersectionIndex_flipCrossing_self (c₀ : Fin n) :
    (D.flipCrossing c₀).intersectionIndex c₀ = D.intersectionIndex c₀ := by
  rw [intersectionIndex_def, intersectionIndex_def]
  have hr : (D.flipCrossing c₀).leadOutFinset c₀ = D.leadOutFinset c₀ := by
    ext e
    by_cases he : e = c₀
    · subst he
      simp
    · simp [pointsOutOfLead_def, he]
  have hl : (D.flipCrossing c₀).leadInFinset c₀ = D.leadInFinset c₀ := by
    ext e
    by_cases he : e = c₀
    · subst he
      simp
    · simp [pointsIntoLead_def, he]
  rw [hr, hl]
  congr 1
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne : e ≠ c₀ := fun h ↦ by subst h; simp at he
    simp [hne]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne : e ≠ c₀ := fun h ↦ by subst h; simp at he
    simp [hne]

/-- Flipping crossing `c₀` negates the degree of `c₀`. -/
@[simp]
theorem degree_flipCrossing_self (c₀ : Fin n) :
    (D.flipCrossing c₀).degree c₀ = -D.degree c₀ := by
  rw [degree_eq_if_isLeadLeft, degree_eq_if_isLeadLeft, isLeadLeft_flipCrossing_self,
    intersectionIndex_flipCrossing_self]
  cases D.isLeadLeft c₀ <;> simp

/-- Flipping crossing `c₀` preserves the intersection index at every other crossing `c ≠ c₀`. -/
theorem intersectionIndex_flipCrossing_ne {c₀ c : Fin n} (hc : c ≠ c₀) :
    (D.flipCrossing c₀).intersectionIndex c = D.intersectionIndex c := by
  let iTerm : BasedOrientedGaussCode n → Fin n → Fin n → ℤ := fun G c e ↦
    (if G.pointsOutOfLead c e then ((G.sign e : ℤˣ) : ℤ) else 0) -
      (if G.pointsIntoLead c e then ((G.sign e : ℤˣ) : ℤ) else 0)
  have hi (G : BasedOrientedGaussCode n) :
      G.intersectionIndex c = ∑ e : Fin n, iTerm G c e := by
    simp only [intersectionIndex_def, leadOutFinset_def, leadInFinset_def, iTerm,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [hi, hi]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e = c₀
  · subst he
    simp only [iTerm, pointsOutOfLead_flipCrossing_self, pointsIntoLead_flipCrossing_self,
      sign_flipCrossing, ↓reduceIte, Units.val_neg]
    split_ifs <;> ring
  · simp [iTerm, pointsOutOfLead_def, pointsIntoLead_def, he]

/-- Degree under a single-crossing change: `d(c₀)` negates at `c₀` and is unchanged for `c ≠ c₀`. -/
theorem degree_flipCrossing (c₀ c : Fin n) :
    (D.flipCrossing c₀).degree c = if c = c₀ then -D.degree c else D.degree c := by
  split_ifs with hc
  · subst hc
    exact D.degree_flipCrossing_self c
  · rw [degree_eq_if_isLeadLeft, degree_eq_if_isLeadLeft, D.isLeadLeft_flipCrossing_ne hc,
      D.intersectionIndex_flipCrossing_ne hc]

/-- Flipping crossing `c₀` preserves the modulus `|d(c)|` of every chord degree. -/
theorem natAbs_degree_flipCrossing (c₀ c : Fin n) :
    (D.degree c).natAbs = ((D.flipCrossing c₀).degree c).natAbs := by
  rw [D.degree_flipCrossing]
  split_ifs <;> simp

/-- Under a single-crossing change at `c₀`, the chord index function `g_c(v)` is invariant at every
other crossing `c ≠ c₀`. -/
theorem gIndex_flipCrossing_ne {c₀ c : Fin n} (hc : c ≠ c₀) :
    (D.flipCrossing c₀).gIndex c =
      phaseRingCast (D.natAbs_degree_flipCrossing c₀ c) (D.gIndex c) := by
  let gTerm : BasedOrientedGaussCode n → (m : ℕ) → Fin n → Fin n → PhaseRing m :=
    fun G m c e ↦
      (if G.pointsRight c e then ((G.sign e : ℤˣ) : ℤ) • (phaseVar (G.degree e) : PhaseRing m)
        else 0) -
      (if G.pointsLeft c e then ((G.sign e : ℤˣ) : ℤ) • (phaseVar (-G.degree e) : PhaseRing m)
        else 0)
  have hg (G : BasedOrientedGaussCode n) :
      G.gIndex c = ∑ e : Fin n, gTerm G (G.degree c).natAbs c e := by
    simp only [gIndex_def, rightFinset_def, leftFinset_def, gTerm, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
  rw [hg, hg, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hcast : phaseRingCast (D.natAbs_degree_flipCrossing c₀ c)
      (gTerm D (D.degree c).natAbs c e) =
      gTerm D ((D.flipCrossing c₀).degree c).natAbs c e := by
    simp only [gTerm, map_sub, phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar]
  rw [hcast]
  by_cases he : e = c₀
  · subst he
    have hr : (D.flipCrossing e).pointsRight c e ↔ D.pointsLeft c e := by
      rw [pointsRight_def, pointsLeft_def, D.isLeadLeft_flipCrossing_ne hc,
        D.pointsOutOfLead_flipCrossing_self, D.pointsIntoLead_flipCrossing_self]
    have hl : (D.flipCrossing e).pointsLeft c e ↔ D.pointsRight c e := by
      rw [pointsLeft_def, pointsRight_def, D.isLeadLeft_flipCrossing_ne hc,
        D.pointsOutOfLead_flipCrossing_self, D.pointsIntoLead_flipCrossing_self]
    by_cases h1 : D.pointsRight c e <;> by_cases h2 : D.pointsLeft c e
    · exact absurd h2 (D.not_pointsLeft_of_pointsRight h1)
    all_goals simp [gTerm, hr, hl, h1, h2]
  · have hr : (D.flipCrossing c₀).pointsRight c e ↔ D.pointsRight c e := by
      simp [pointsRight_def, D.isLeadLeft_flipCrossing_ne hc, pointsOutOfLead_def,
        pointsIntoLead_def, he]
    have hl : (D.flipCrossing c₀).pointsLeft c e ↔ D.pointsLeft c e := by
      simp [pointsLeft_def, D.isLeadLeft_flipCrossing_ne hc, pointsOutOfLead_def,
        pointsIntoLead_def, he]
    simp [gTerm, hr, hl, he, D.degree_flipCrossing]

/-! #### Diagram Product (`D.append E`) -/

section Append

variable {m : ℕ} (E : BasedOrientedGaussCode m)

/-- The second visit of a left-summand chord in `D.append E` comes from `D.secondVisit`. -/
@[simp]
theorem secondVisit_append_castAdd (c : Fin n) :
    (D.append E).secondVisit (Fin.castAdd m c) =
      visitAppendEquiv n m (.inl (D.secondVisit c)) := by
  rw [secondVisit_def, secondVisit_def, overVisit_append_castAdd, underVisit_append_castAdd]
  rcases lt_or_gt_of_ne (D.overVisit_ne_underVisit c) with h | h
  · rw [max_eq_right h.le, max_eq_right (visitAppendEquiv_inl_lt_inl_iff.mpr h).le]
  · rw [max_eq_left h.le, max_eq_left (visitAppendEquiv_inl_lt_inl_iff.mpr h).le]

/-- The second visit of a right-summand chord in `D.append E` comes from `E.secondVisit`. -/
@[simp]
theorem secondVisit_append_natAdd (d : Fin m) :
    (D.append E).secondVisit (Fin.natAdd n d) =
      visitAppendEquiv n m (.inr (E.secondVisit d)) := by
  rw [secondVisit_def, secondVisit_def, overVisit_append_natAdd, underVisit_append_natAdd]
  rcases lt_or_gt_of_ne (E.overVisit_ne_underVisit d) with h | h
  · rw [max_eq_right h.le, max_eq_right (visitAppendEquiv_inr_lt_inr_iff.mpr h).le]
  · rw [max_eq_left h.le, max_eq_left (visitAppendEquiv_inr_lt_inr_iff.mpr h).le]

/-- `isLeadLeft` on a left-summand chord of `D.append E` reduces to `D.isLeadLeft`. -/
@[simp]
theorem isLeadLeft_append_castAdd (c : Fin n) :
    (D.append E).isLeadLeft (Fin.castAdd m c) = D.isLeadLeft c := by
  rw [Bool.eq_iff_iff]
  simp [isLeadLeft_eq_true_iff, visitAppendEquiv_inl_lt_inl_iff]

/-- `isLeadLeft` on a right-summand chord of `D.append E` reduces to `E.isLeadLeft`. -/
@[simp]
theorem isLeadLeft_append_natAdd (d : Fin m) :
    (D.append E).isLeadLeft (Fin.natAdd n d) = E.isLeadLeft d := by
  rw [Bool.eq_iff_iff]
  simp [isLeadLeft_eq_true_iff, visitAppendEquiv_inr_lt_inr_iff]

private theorem not_inInterior_append_castAdd_natAdd (c : Fin n) (y : Fin (2 * m)) :
    ¬ (D.append E).inInterior (Fin.castAdd m c) (visitAppendEquiv n m (.inr y)) := by
  rw [inInterior_def]
  rintro ⟨_, h2⟩
  rw [secondVisit_append_castAdd] at h2
  exact lt_asymm (visitAppendEquiv_inl_lt_inr (D.secondVisit c) y) h2

private theorem not_inInterior_append_natAdd_castAdd (d : Fin m) (x : Fin (2 * n)) :
    ¬ (D.append E).inInterior (Fin.natAdd n d) (visitAppendEquiv n m (.inl x)) := by
  rw [inInterior_def]
  rintro ⟨h1, _⟩
  rw [firstVisit_append_natAdd] at h1
  exact lt_asymm (visitAppendEquiv_inl_lt_inr x (E.firstVisit d)) h1

/-- `pointsIntoLead` between two left-summand chords of `D.append E` reduces to `D`. -/
@[simp]
theorem pointsIntoLead_append_castAdd_left (c e : Fin n) :
    (D.append E).pointsIntoLead (Fin.castAdd m c) (Fin.castAdd m e) ↔ D.pointsIntoLead c e := by
  simp [pointsIntoLead_def, inInterior_def, inExterior_def, visitAppendEquiv_inl_lt_inl_iff]

/-- `pointsOutOfLead` between two left-summand chords of `D.append E` reduces to `D`. -/
@[simp]
theorem pointsOutOfLead_append_castAdd_left (c e : Fin n) :
    (D.append E).pointsOutOfLead (Fin.castAdd m c) (Fin.castAdd m e) ↔
      D.pointsOutOfLead c e := by
  simp [pointsOutOfLead_def, inInterior_def, inExterior_def, visitAppendEquiv_inl_lt_inl_iff]

/-- No right-summand chord of `D.append E` points into the lead side of a left-summand chord. -/
@[simp]
theorem pointsIntoLead_append_castAdd_right (c : Fin n) (d : Fin m) :
    ¬ (D.append E).pointsIntoLead (Fin.castAdd m c) (Fin.natAdd n d) := by
  rw [pointsIntoLead_def]
  rintro ⟨h1, _⟩
  exact not_inInterior_append_castAdd_natAdd D E c (E.overVisit d) (by simpa using h1)

/-- No right-summand chord of `D.append E` points out of the lead side of a left-summand
chord. -/
@[simp]
theorem pointsOutOfLead_append_castAdd_right (c : Fin n) (d : Fin m) :
    ¬ (D.append E).pointsOutOfLead (Fin.castAdd m c) (Fin.natAdd n d) := by
  rw [pointsOutOfLead_def]
  rintro ⟨_, h2⟩
  exact not_inInterior_append_castAdd_natAdd D E c (E.underVisit d) (by simpa using h2)

/-- `pointsIntoLead` between two right-summand chords of `D.append E` reduces to `E`. -/
@[simp]
theorem pointsIntoLead_append_natAdd_right (d e : Fin m) :
    (D.append E).pointsIntoLead (Fin.natAdd n d) (Fin.natAdd n e) ↔ E.pointsIntoLead d e := by
  simp [pointsIntoLead_def, inInterior_def, inExterior_def, visitAppendEquiv_inr_lt_inr_iff]

/-- `pointsOutOfLead` between two right-summand chords of `D.append E` reduces to `E`. -/
@[simp]
theorem pointsOutOfLead_append_natAdd_right (d e : Fin m) :
    (D.append E).pointsOutOfLead (Fin.natAdd n d) (Fin.natAdd n e) ↔ E.pointsOutOfLead d e := by
  simp [pointsOutOfLead_def, inInterior_def, inExterior_def, visitAppendEquiv_inr_lt_inr_iff]

/-- No left-summand chord of `D.append E` points into the lead side of a right-summand chord. -/
@[simp]
theorem pointsIntoLead_append_natAdd_left (d : Fin m) (c : Fin n) :
    ¬ (D.append E).pointsIntoLead (Fin.natAdd n d) (Fin.castAdd m c) := by
  rw [pointsIntoLead_def]
  rintro ⟨h1, _⟩
  exact not_inInterior_append_natAdd_castAdd D E d (D.overVisit c) (by simpa using h1)

/-- No left-summand chord of `D.append E` points out of the lead side of a right-summand
chord. -/
@[simp]
theorem pointsOutOfLead_append_natAdd_left (d : Fin m) (c : Fin n) :
    ¬ (D.append E).pointsOutOfLead (Fin.natAdd n d) (Fin.castAdd m c) := by
  rw [pointsOutOfLead_def]
  rintro ⟨_, h2⟩
  exact not_inInterior_append_natAdd_castAdd D E d (D.underVisit c) (by simpa using h2)

/-- `pointsRight` between two left-summand chords of `D.append E` reduces to `D`. -/
@[simp]
theorem pointsRight_append_castAdd_left (c e : Fin n) :
    (D.append E).pointsRight (Fin.castAdd m c) (Fin.castAdd m e) ↔ D.pointsRight c e := by
  simp [pointsRight_def]

/-- `pointsLeft` between two left-summand chords of `D.append E` reduces to `D`. -/
@[simp]
theorem pointsLeft_append_castAdd_left (c e : Fin n) :
    (D.append E).pointsLeft (Fin.castAdd m c) (Fin.castAdd m e) ↔ D.pointsLeft c e := by
  simp [pointsLeft_def]

/-- No right-summand chord of `D.append E` points to the right of a left-summand chord. -/
@[simp]
theorem pointsRight_append_castAdd_right (c : Fin n) (d : Fin m) :
    ¬ (D.append E).pointsRight (Fin.castAdd m c) (Fin.natAdd n d) := by
  rw [pointsRight_def]
  cases D.isLeadLeft c <;> simp

/-- No right-summand chord of `D.append E` points to the left of a left-summand chord. -/
@[simp]
theorem pointsLeft_append_castAdd_right (c : Fin n) (d : Fin m) :
    ¬ (D.append E).pointsLeft (Fin.castAdd m c) (Fin.natAdd n d) := by
  rw [pointsLeft_def]
  cases D.isLeadLeft c <;> simp

/-- `pointsRight` between two right-summand chords of `D.append E` reduces to `E`. -/
@[simp]
theorem pointsRight_append_natAdd_right (d e : Fin m) :
    (D.append E).pointsRight (Fin.natAdd n d) (Fin.natAdd n e) ↔ E.pointsRight d e := by
  simp [pointsRight_def]

/-- `pointsLeft` between two right-summand chords of `D.append E` reduces to `E`. -/
@[simp]
theorem pointsLeft_append_natAdd_right (d e : Fin m) :
    (D.append E).pointsLeft (Fin.natAdd n d) (Fin.natAdd n e) ↔ E.pointsLeft d e := by
  simp [pointsLeft_def]

/-- No left-summand chord of `D.append E` points to the right of a right-summand chord. -/
@[simp]
theorem pointsRight_append_natAdd_left (d : Fin m) (c : Fin n) :
    ¬ (D.append E).pointsRight (Fin.natAdd n d) (Fin.castAdd m c) := by
  rw [pointsRight_def]
  cases E.isLeadLeft d <;> simp

/-- No left-summand chord of `D.append E` points to the left of a right-summand chord. -/
@[simp]
theorem pointsLeft_append_natAdd_left (d : Fin m) (c : Fin n) :
    ¬ (D.append E).pointsLeft (Fin.natAdd n d) (Fin.castAdd m c) := by
  rw [pointsLeft_def]
  cases E.isLeadLeft d <;> simp

/-- The degree of a left-summand chord in `D.append E` equals its degree in `D`. -/
@[simp]
theorem degree_append_castAdd (c : Fin n) :
    (D.append E).degree (Fin.castAdd m c) = D.degree c := by
  simp only [degree_eq_sum_sign, rightFinset_def, leftFinset_def, Finset.sum_filter,
    Fin.sum_univ_add]
  simp

/-- The degree of a right-summand chord in `D.append E` equals its degree in `E`. -/
@[simp]
theorem degree_append_natAdd (d : Fin m) :
    (D.append E).degree (Fin.natAdd n d) = E.degree d := by
  simp only [degree_eq_sum_sign, rightFinset_def, leftFinset_def, Finset.sum_filter,
    Fin.sum_univ_add]
  simp

/-- The intersection index of a left-summand chord in `D.append E` equals its index in `D`. -/
@[simp]
theorem intersectionIndex_append_castAdd (c : Fin n) :
    (D.append E).intersectionIndex (Fin.castAdd m c) = D.intersectionIndex c := by
  simp only [intersectionIndex_def, leadOutFinset_def, leadInFinset_def, Finset.sum_filter,
    Fin.sum_univ_add]
  simp

/-- The intersection index of a right-summand chord in `D.append E` equals its index in `E`. -/
@[simp]
theorem intersectionIndex_append_natAdd (d : Fin m) :
    (D.append E).intersectionIndex (Fin.natAdd n d) = E.intersectionIndex d := by
  simp only [intersectionIndex_def, leadOutFinset_def, leadInFinset_def, Finset.sum_filter,
    Fin.sum_univ_add]
  simp

/-- The chord index function `g_c` of a left-summand chord in `D.append E` restricts via
`phaseRingCast` to `D.gIndex c`. -/
theorem gIndex_append_castAdd (c : Fin n) :
    (D.append E).gIndex (Fin.castAdd m c) =
      phaseRingCast (congrArg Int.natAbs (D.degree_append_castAdd E c).symm) (D.gIndex c) := by
  simp only [gIndex_def, rightFinset_def, leftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar, Fin.sum_univ_add,
    pointsRight_append_castAdd_left, pointsRight_append_castAdd_right,
    pointsLeft_append_castAdd_left, pointsLeft_append_castAdd_right,
    sign_append_castAdd, degree_append_castAdd, ↓reduceIte, Finset.sum_const_zero, add_zero]

/-- The chord index function `g_d` of a right-summand chord in `D.append E` restricts via
`phaseRingCast` to `E.gIndex d`. -/
theorem gIndex_append_natAdd (d : Fin m) :
    (D.append E).gIndex (Fin.natAdd n d) =
      phaseRingCast (congrArg Int.natAbs (D.degree_append_natAdd E d).symm) (E.gIndex d) := by
  simp only [gIndex_def, rightFinset_def, leftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar, Fin.sum_univ_add,
    pointsRight_append_natAdd_left, pointsRight_append_natAdd_right,
    pointsLeft_append_natAdd_left, pointsLeft_append_natAdd_right,
    sign_append_natAdd, degree_append_natAdd, ↓reduceIte, Finset.sum_const_zero, zero_add]

end Append

end Operations

end TauCeti.BasedOrientedGaussCode
