/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.Region.Triangle
public import PaperLib.KnotTheory.Reidemeister.PolyakMinimalFourMoves.ArnoldPerestroikaJumps
public import TauCeti.KnotTheory.PDCode.Trefoil

import PaperLib.KnotTheory.PDCode.Region.Basic
import PaperLib.KnotTheory.PDCode.Region.Clasp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.PDCode.Oriented.Component

/-!
# Standard Kink Family and Trefoil Realizations for Arnold's Plane-Curve Invariants

This module constructs explicit winding numberings and Gauss traversals on
`TauCeti.OrientedPDCode.positiveKink` (realizing Arnold's standard curves `K₀` with
`(J⁺, J⁻, St) = (0, -1, 0)` and `K_{±2}` with `(J⁺, J⁻, St) = (-2, -3, 1)`) and on
`TauCeti.rightHandedTrefoilPDCode` (realizing `(J⁺, J⁻, St) = (0, -3, 1)` together with explicit
direct and inverse same-face clasp births).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BKLDowkerPolyak.positiveKinkWindingNum`
* `PaperLib.KnotTheory.BKLDowkerPolyak.positiveKinkTraversal`
* `PaperLib.KnotTheory.BKLDowkerPolyak.trefoilWindingNum`
* `PaperLib.KnotTheory.BKLDowkerPolyak.trefoilTraversal`

## Main results

* `PaperLib.KnotTheory.BKLDowkerPolyak.positiveKink_arnold_invariants`
* `PaperLib.KnotTheory.BKLDowkerPolyak.trefoil_arnold_invariants`

## References

* V. I. Arnold, *Topological Invariants of Plane Curves and Caustics*, University Lecture Series 5,
  AMS (1994).
* O. Viro, *Generic immersions of the circle to surfaces and the complex topology of real algebraic
  curves*, Amer. Math. Soc. Transl. Ser. 2, 173 (1996), 231–252.
* A. Shumakovich, *Explicit formulas for the strangeness of plane curves*, Algebra i Analiz 7
  (1995), 165–199.
-/

namespace PaperLib.KnotTheory.BKLDowkerPolyak

public section

open TauCeti

/-- Parametric winding numbering on `OrientedPDCode.positiveKink`:
`c = 0` realizes Arnold's figure-eight curve `K₀` (`J⁺ = 0, J⁻ = -1, St = 0`);
`c = 1` and `c = -1` realize Arnold's nested curves `K₂` and `K_{-2}` (`J⁺ = -2, J⁻ = -3, St = 1`).
-/
noncomputable def positiveKinkWindingNum (c : ℤ) :
    OrientedPDCode.positiveKink.toPDCode.Face → ℤ :=
  fun f => ![c - 1, c, c + 1] (positiveKinkFaceEquiv.symm f)

/-- Evaluation of `positiveKinkWindingNum` on the three faces of `positiveKink`. -/
@[simp] theorem positiveKinkWindingNum_apply (c : ℤ) (k : Fin 3) :
    positiveKinkWindingNum c (positiveKinkFaceEquiv k) = ![c - 1, c, c + 1] k := by
  simp [positiveKinkWindingNum]

/-- Canonical Gauss traversal of `OrientedPDCode.positiveKink` visiting outgoing half-edges
`1` then `2`. -/
def positiveKinkTraversal :
    Fin (2 * 1) ≃ {h : Fin (4 * 1) // OrientedPDCode.positiveKink.orientation h = true} where
  toFun := fun i => match i with
    | ⟨0, _⟩ => ⟨1, by rw [OrientedPDCode.orientation_positiveKink]; decide⟩
    | ⟨1, _⟩ => ⟨2, by rw [OrientedPDCode.orientation_positiveKink]; decide⟩
  invFun := fun x => if x.1 = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩
    rw [OrientedPDCode.orientation_positiveKink] at hx
    fin_cases x <;> simp at hx ⊢

/-- `positiveKinkWindingNum c` is a valid winding numbering for every `c : ℤ`,
`positiveKinkTraversal` is a valid Gauss traversal, and the Arnold invariants are
`J⁻ = -1 - 2c²`, `J⁺ = -2c²`, `St = c²`. -/
theorem positiveKink_arnold_invariants (c : ℤ) :
    OrientedPDCode.positiveKink.IsAlexanderNumbering (positiveKinkWindingNum c) ∧
    IsGaussTraversal OrientedPDCode.positiveKink positiveKinkTraversal ∧
    arnoldJMinus OrientedPDCode.positiveKink (positiveKinkWindingNum c) = -1 - 2 * c ^ 2 ∧
    arnoldJPlus OrientedPDCode.positiveKink (positiveKinkWindingNum c) = -(2 * c ^ 2) ∧
    arnoldSt OrientedPDCode.positiveKink (positiveKinkWindingNum c)
      positiveKinkTraversal (by omega) = c ^ 2 := by
  have hct := positiveKink_corners_table
  dsimp only at hct
  have hcr (s : Fin 4) : OrientedPDCode.positiveKink.crossing 0 s = s := by
    rw [PDCode.crossing_apply, OrientedPDCode.toPDCode_positiveKink, PDCode.kink_halfEdge]
    apply Fin.ext
    change (PDCode.crossingSlotEquiv 1 (0, s)).val = s.val
    rw [PDCode.crossingSlotEquiv_apply_val]; simp
  have hcs : OrientedPDCode.positiveKink.cornerSlot 0 0 = 1 ∧
      OrientedPDCode.positiveKink.cornerSlot 0 1 = 2 ∧
      OrientedPDCode.positiveKink.cornerSlot 0 2 = 3 ∧
      OrientedPDCode.positiveKink.cornerSlot 0 3 = 0 := by
    have hoo : OrientedPDCode.positiveKink.overOutgoingSlot 0 = 1 := by
      rw [OrientedPDCode.overOutgoingSlot_def]
      have hop : OrientedPDCode.positiveKink.overPair 0 = true := by
        rw [OrientedPDCode.toPDCode_positiveKink, PDCode.kink_overPair]
      rw [hop, hcr, OrientedPDCode.orientation_positiveKink]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [OrientedPDCode.cornerSlot_def, OrientedPDCode.crossingSign_positiveKink, hoo]
  have hf0 : OrientedPDCode.positiveKink.toPDCode.face 0 = positiveKinkFaceEquiv 0 := by
    have := hct.2.2.2
    rw [OrientedPDCode.cornerD_def, OrientedPDCode.cornerFace_def, hcs.2.2.2, hcr] at this
    exact this
  have hf1 : OrientedPDCode.positiveKink.toPDCode.face 1 = positiveKinkFaceEquiv 1 := by
    have := hct.1
    rw [OrientedPDCode.cornerA_def, OrientedPDCode.cornerFace_def, hcs.1, hcr] at this
    exact this
  have hf2 : OrientedPDCode.positiveKink.toPDCode.face 2 = positiveKinkFaceEquiv 2 := by
    have := hct.2.1
    rw [OrientedPDCode.cornerB_def, OrientedPDCode.cornerFace_def, hcs.2.1, hcr] at this
    exact this
  have hf3 : OrientedPDCode.positiveKink.toPDCode.face 3 = positiveKinkFaceEquiv 1 := by
    have := hct.2.2.1
    rw [OrientedPDCode.cornerC_def, OrientedPDCode.cornerFace_def, hcs.2.2.1, hcr] at this
    exact this
  have hcs1 (s : Fin 4) : PDCode.crossingSlotEquiv 1 (0, s) = s := by
    apply Fin.ext; rw [PDCode.crossingSlotEquiv_apply_val]; simp
  have hep (x : Fin 4) : OrientedPDCode.positiveKink.edgePair.val x =
      ![(1 : Fin 4), 0, 3, 2] x := by
    rw [OrientedPDCode.toPDCode_positiveKink]
    have h0 := PDCode.kink_edgePair_apply 0 x
    rw [hcs1, hcs1, PDCode.slotSmoothing_true] at h0
    rw [h0]; fin_cases x <;> decide
  have hwn : OrientedPDCode.positiveKink.IsAlexanderNumbering (positiveKinkWindingNum c) := by
    rw [OrientedPDCode.isAlexanderNumbering_iff]; intro x
    rw [hep x]
    fin_cases x <;>
      simp [hf0, hf1, hf2, hf3, OrientedPDCode.orientation_positiveKink]
  have hgt : IsGaussTraversal OrientedPDCode.positiveKink positiveKinkTraversal := by
    rw [isGaussTraversal_iff]; intro i
    apply Subtype.ext
    rw [OrientedPDCode.componentPermOutgoing_apply]
    change (positiveKinkTraversal (finRotate (2 * 1) i)).1 =
      OrientedPDCode.positiveKink.toPDCode.componentPerm (positiveKinkTraversal i).1
    rw [PDCode.componentPerm_apply]
    fin_cases i
    · change (2 : Fin 4) = OrientedPDCode.positiveKink.crossingTurn
        (OrientedPDCode.positiveKink.edgePair.val 1)
      rw [hep 1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hcr 0, PDCode.crossing_apply, PDCode.crossingTurn_crossing,
        PDCode.oppositeCrossingSlot_apply, hcr]; rfl
    · change (1 : Fin 4) = OrientedPDCode.positiveKink.crossingTurn
        (OrientedPDCode.positiveKink.edgePair.val 2)
      rw [hep 2]; simp only [Matrix.cons_val]
      rw [← hcr 3, PDCode.crossing_apply, PDCode.crossingTurn_crossing,
        PDCode.oppositeCrossingSlot_apply, hcr]; rfl
  have hslot : OrientedPDCode.positiveKink.leftInSlot 0 = 0 := by
    rw [OrientedPDCode.leftInSlot_def, hcr, hcr, OrientedPDCode.orientation_positiveKink,
      OrientedPDCode.orientation_positiveKink]; rfl
  have hind : crossingAlexIndex OrientedPDCode.positiveKink (positiveKinkWindingNum c) 0 = c := by
    rw [crossingAlexIndex_def, hslot, hcr, hf0]; simp
  have hjm : arnoldJMinus OrientedPDCode.positiveKink (positiveKinkWindingNum c) =
      -1 - 2 * c ^ 2 := by
    rw [arnoldJMinus_def, ← Equiv.sum_comp positiveKinkFaceEquiv,
      Fin.sum_univ_three, Fin.sum_univ_one, hind]
    simp only [positiveKinkWindingNum_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hjp : arnoldJPlus OrientedPDCode.positiveKink (positiveKinkWindingNum c) = -(2 * c ^ 2) := by
    rw [arnoldJPlus_def, hjm]; ring
  have hst : arnoldSt OrientedPDCode.positiveKink (positiveKinkWindingNum c)
      positiveKinkTraversal (by omega) = c ^ 2 := by
    rw [arnoldSt_def, Fin.sum_univ_one, hind]
    have hsgn : shumakovichSign OrientedPDCode.positiveKink positiveKinkTraversal 0 = -1 := by
      rw [shumakovichSign_def]
      have h2 : (⟨OrientedPDCode.positiveKink.crossing 0
          (OrientedPDCode.positiveKink.leftInSlot 0 + 2),
          OrientedPDCode.orientation_leftInSlot_add_two OrientedPDCode.positiveKink 0⟩ :
          {h : Fin 4 // OrientedPDCode.positiveKink.orientation h = true}) =
          positiveKinkTraversal 1 := by
        apply Subtype.ext
        change OrientedPDCode.positiveKink.crossing 0
            (OrientedPDCode.positiveKink.leftInSlot 0 + 2) = (positiveKinkTraversal 1).1
        rw [hslot, hcr]; rfl
      have h1 : (⟨OrientedPDCode.positiveKink.crossing 0
          (OrientedPDCode.positiveKink.leftInSlot 0 + 1),
          OrientedPDCode.orientation_leftInSlot_add_one OrientedPDCode.positiveKink 0⟩ :
          {h : Fin 4 // OrientedPDCode.positiveKink.orientation h = true}) =
          positiveKinkTraversal 0 := by
        apply Subtype.ext
        change OrientedPDCode.positiveKink.crossing 0
            (OrientedPDCode.positiveKink.leftInSlot 0 + 1) = (positiveKinkTraversal 0).1
        rw [hslot, hcr]; rfl
      rw [h2, h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; decide
    have hb0 : OrientedPDCode.positiveKink.crossingTurn
        (positiveKinkTraversal ⟨0, by omega⟩).1 = 3 := by
      change OrientedPDCode.positiveKink.crossingTurn 1 = 3
      rw [← hcr 1, PDCode.crossing_apply, PDCode.crossingTurn_crossing,
        PDCode.oppositeCrossingSlot_apply, hcr]; rfl
    rw [hsgn, hb0, hep 3, hf3, show (![(1 : Fin 4), 0, 3, 2] 3) = 2 by rfl, hf2,
      positiveKinkWindingNum_apply, positiveKinkWindingNum_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]; ring
  exact ⟨hwn, hgt, hjm, hjp, hst⟩

/-- Standard winding numbering on `rightHandedTrefoilPDCode` (`F 1` exterior with `λ = 0`,
`F 0, F 2, F 4` with `λ = 1`, central triangle `F 3` with `λ = 2`). -/
noncomputable def trefoilWindingNum : rightHandedTrefoilPDCode.toPDCode.Face → ℤ :=
  fun f => ![(1 : ℤ), 0, 1, 2, 1] (rightHandedTrefoilFaceEquiv.symm f)

/-- Evaluation of `trefoilWindingNum` on the five faces of `rightHandedTrefoilPDCode`. -/
@[simp] theorem trefoilWindingNum_apply (k : Fin 5) :
    trefoilWindingNum (rightHandedTrefoilFaceEquiv k) = ![(1 : ℤ), 0, 1, 2, 1] k := by
  simp [trefoilWindingNum]

/-- Canonical Gauss traversal of `rightHandedTrefoilPDCode` visiting the six outgoing half-edges
`(0, 2) → (1, 3) → (2, 2) → (0, 3) → (1, 2) → (2, 3)`. -/
def trefoilTraversal :
    Fin (2 * 3) ≃ {h : Fin (4 * 3) // rightHandedTrefoilPDCode.orientation h = true} where
  toFun := fun k =>
    let p : Fin 3 × Fin 4 := ![(0, 2), (1, 3), (2, 2), (0, 3), (1, 2), (2, 3)] k
    ⟨PDCode.crossingSlotEquiv 3 p, by
      rw [rightHandedTrefoilPDCode_orientation_crossing]
      fin_cases k <;> decide⟩
  invFun := fun x =>
    let p := (PDCode.crossingSlotEquiv 3).symm x.1
    match p.1, p.2 with
    | 0, 2 => 0 | 1, 3 => 1 | 2, 2 => 2 | 0, 3 => 3 | 1, 2 => 4 | _, _ => 5
  left_inv := by intro k; fin_cases k <;> simp
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
    have hx' : decide (2 ≤ s.val) = true := by
      rwa [rightHandedTrefoilPDCode_orientation_crossing] at hx
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
      first | exact absurd hx' (by decide) | simp

/-- Trefoil Arnold invariants together with explicit direct (`ΔJ⁺ = +2, ΔJ⁻ = 0`) and inverse
(`ΔJ⁺ = 0, ΔJ⁻ = -2`) same-face clasp births on `rightHandedTrefoilPDCode`. -/
theorem trefoil_arnold_invariants :
    rightHandedTrefoilPDCode.IsAlexanderNumbering trefoilWindingNum ∧
    IsGaussTraversal rightHandedTrefoilPDCode trefoilTraversal ∧
    arnoldJMinus rightHandedTrefoilPDCode trefoilWindingNum = -3 ∧
    arnoldJPlus rightHandedTrefoilPDCode trefoilWindingNum = 0 ∧
    arnoldSt rightHandedTrefoilPDCode trefoilWindingNum trefoilTraversal (by omega) = 1 ∧
    (∃ (p q : Fin 12) (hqp : q ≠ p) (hqe : q ≠ rightHandedTrefoilPDCode.edgePair.val p)
      (hface : rightHandedTrefoilPDCode.toPDCode.face (rightHandedTrefoilPDCode.edgePair.val p) =
        rightHandedTrefoilPDCode.toPDCode.face q),
      rightHandedTrefoilPDCode.orientation p = rightHandedTrefoilPDCode.orientation q ∧
      arnoldJPlus (rightHandedTrefoilPDCode.insertClasp p q true hqp hqe)
        (insertClaspWindingNum rightHandedTrefoilPDCode trefoilWindingNum p q true hqp hqe hface) -
        arnoldJPlus rightHandedTrefoilPDCode trefoilWindingNum = 2 ∧
      arnoldJMinus (rightHandedTrefoilPDCode.insertClasp p q true hqp hqe)
        (insertClaspWindingNum rightHandedTrefoilPDCode trefoilWindingNum p q true hqp hqe hface) -
        arnoldJMinus rightHandedTrefoilPDCode trefoilWindingNum = 0) ∧
    (∃ (p q : Fin 12) (hqp : q ≠ p) (hqe : q ≠ rightHandedTrefoilPDCode.edgePair.val p)
      (hface : rightHandedTrefoilPDCode.toPDCode.face (rightHandedTrefoilPDCode.edgePair.val p) =
        rightHandedTrefoilPDCode.toPDCode.face q),
      rightHandedTrefoilPDCode.orientation p ≠ rightHandedTrefoilPDCode.orientation q ∧
      arnoldJPlus (rightHandedTrefoilPDCode.insertClasp p q true hqp hqe)
        (insertClaspWindingNum rightHandedTrefoilPDCode trefoilWindingNum p q true hqp hqe hface) -
        arnoldJPlus rightHandedTrefoilPDCode trefoilWindingNum = 0 ∧
      arnoldJMinus (rightHandedTrefoilPDCode.insertClasp p q true hqp hqe)
        (insertClaspWindingNum rightHandedTrefoilPDCode trefoilWindingNum p q true hqp hqe hface) -
        arnoldJMinus rightHandedTrefoilPDCode trefoilWindingNum = -2) := by
  have htc := rightHandedTrefoilPDCode_corners
  dsimp only at htc
  have hcr (i : Fin 3) (s : Fin 4) :
      rightHandedTrefoilPDCode.crossing i s = PDCode.crossingSlotEquiv 3 (i, s) := by
    rw [PDCode.crossing_apply, rightHandedTrefoilPDCode_halfEdge]; rfl
  have hcs (i : Fin 3) :
      rightHandedTrefoilPDCode.cornerSlot i 0 = 2 ∧
      rightHandedTrefoilPDCode.cornerSlot i 1 = 3 ∧
      rightHandedTrefoilPDCode.cornerSlot i 2 = 0 ∧
      rightHandedTrefoilPDCode.cornerSlot i 3 = 1 := by
    have hoo : rightHandedTrefoilPDCode.overOutgoingSlot i = 2 := by
      simp only [OrientedPDCode.overOutgoingSlot_def, rightHandedTrefoilPDCode_overPair, hcr,
        rightHandedTrefoilPDCode_orientation_crossing]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [OrientedPDCode.cornerSlot_def, rightHandedTrefoilPDCode_crossingSign, hoo]
  have hface_tbl (i : Fin 3) (s : Fin 4) :
      rightHandedTrefoilPDCode.toPDCode.face (PDCode.crossingSlotEquiv 3 (i, s)) =
        rightHandedTrefoilFaceEquiv (match i, s with
          | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
          | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 4 | 1, 3 => 3
          | 2, 0 => 4 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 3) := by
    rcases htc with ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩⟩
    simp only [OrientedPDCode.cornerA_def, OrientedPDCode.cornerB_def,
      OrientedPDCode.cornerC_def, OrientedPDCode.cornerD_def, OrientedPDCode.cornerFace_def,
      hcr] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23
    rcases hcs 0 with ⟨c00, c01, c02, c03⟩
    rcases hcs 1 with ⟨c10, c11, c12, c13⟩
    rcases hcs 2 with ⟨c20, c21, c22, c23⟩
    rw [c00] at h00; rw [c01] at h01; rw [c02] at h02; rw [c03] at h03
    rw [c10] at h10; rw [c11] at h11; rw [c12] at h12; rw [c13] at h13
    rw [c20] at h20; rw [c21] at h21; rw [c22] at h22; rw [c23] at h23
    fin_cases i <;> fin_cases s <;> assumption
  obtain ⟨hp02, hp11, hp13, hp20, hp22, hp01, hp03, hp10, hp12, hp21, hp23, hp00⟩ :=
    rightHandedTrefoilArcPair_pairs
  have hwn : rightHandedTrefoilPDCode.IsAlexanderNumbering trefoilWindingNum := by
    rw [OrientedPDCode.isAlexanderNumbering_iff]; intro x
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
    rw [rightHandedTrefoilPDCode_edgePair_apply, rightHandedTrefoilPDCode_orientation_crossing]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [hp02, hp11, hp13, hp20, hp22, hp01, hp03, hp10, hp12, hp21, hp23, hp00, hface_tbl]
  have hgt : IsGaussTraversal rightHandedTrefoilPDCode trefoilTraversal := by
    rw [isGaussTraversal_iff]; intro k
    apply Subtype.ext
    rw [OrientedPDCode.componentPermOutgoing_apply]
    change (trefoilTraversal (finRotate (2 * 3) k)).1 =
      rightHandedTrefoilPDCode.toPDCode.componentPerm (trefoilTraversal k).1
    rw [PDCode.componentPerm_apply]
    have hstep_tref (i j : Fin 3) (s t : Fin 4)
        (hpair : rightHandedTrefoilArcPair.val (i, s) = (j, t)) :
        rightHandedTrefoilPDCode.crossingTurn
            (rightHandedTrefoilPDCode.edgePair.val (PDCode.crossingSlotEquiv 3 (i, s))) =
          PDCode.crossingSlotEquiv 3 (j, t + 2) := by
      rw [rightHandedTrefoilPDCode_edgePair_apply, hpair, ← hcr j t, PDCode.crossing_apply,
        PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply, hcr]
    fin_cases k
    · exact (hstep_tref 0 1 2 1 hp02).symm
    · exact (hstep_tref 1 2 3 0 hp13).symm
    · exact (hstep_tref 2 0 2 1 hp22).symm
    · exact (hstep_tref 0 1 3 0 hp03).symm
    · exact (hstep_tref 1 2 2 1 hp12).symm
    · exact (hstep_tref 2 0 3 0 hp23).symm
  have hslot (i : Fin 3) : rightHandedTrefoilPDCode.leftInSlot i = 1 := by
    rw [OrientedPDCode.leftInSlot_def, hcr, hcr, rightHandedTrefoilPDCode_orientation_crossing,
      rightHandedTrefoilPDCode_orientation_crossing]; rfl
  have hind (i : Fin 3) : crossingAlexIndex rightHandedTrefoilPDCode trefoilWindingNum i = 1 := by
    rw [crossingAlexIndex_def, hslot, hcr, hface_tbl]
    fin_cases i <;> simp
  have hjm : arnoldJMinus rightHandedTrefoilPDCode trefoilWindingNum = -3 := by
    rw [arnoldJMinus_def, ← Equiv.sum_comp rightHandedTrefoilFaceEquiv,
      Fin.sum_univ_five, Fin.sum_univ_three]
    simp only [trefoilWindingNum_apply, hind, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hjp : arnoldJPlus rightHandedTrefoilPDCode trefoilWindingNum = 0 := by
    rw [arnoldJPlus_def, hjm]; norm_num
  have hst :
      arnoldSt rightHandedTrefoilPDCode trefoilWindingNum trefoilTraversal (by omega) = 1 := by
    rw [arnoldSt_def, Fin.sum_univ_three]
    have hsgn_mk (i : Fin 3) (k2 k1 : Fin 6)
        (hk2 : (trefoilTraversal k2).1 = PDCode.crossingSlotEquiv 3 (i, 3))
        (hk1 : (trefoilTraversal k1).1 = PDCode.crossingSlotEquiv 3 (i, 2)) :
        shumakovichSign rightHandedTrefoilPDCode trefoilTraversal i =
          if (k2 : ℕ) < (k1 : ℕ) then 1 else -1 := by
      rw [shumakovichSign_def]
      have h2 : (⟨rightHandedTrefoilPDCode.crossing i (rightHandedTrefoilPDCode.leftInSlot i + 2),
          OrientedPDCode.orientation_leftInSlot_add_two rightHandedTrefoilPDCode i⟩ :
          {h : Fin 12 // rightHandedTrefoilPDCode.orientation h = true}) = trefoilTraversal k2 := by
        apply Subtype.ext; change rightHandedTrefoilPDCode.crossing i _ = _
        rw [hslot, hcr, hk2]; rfl
      have h1 : (⟨rightHandedTrefoilPDCode.crossing i (rightHandedTrefoilPDCode.leftInSlot i + 1),
          OrientedPDCode.orientation_leftInSlot_add_one rightHandedTrefoilPDCode i⟩ :
          {h : Fin 12 // rightHandedTrefoilPDCode.orientation h = true}) = trefoilTraversal k1 := by
        apply Subtype.ext; change rightHandedTrefoilPDCode.crossing i _ = _
        rw [hslot, hcr, hk1]; rfl
      rw [h2, h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hs0 : shumakovichSign rightHandedTrefoilPDCode trefoilTraversal 0 = -1 := by
      rw [hsgn_mk 0 3 0 rfl rfl]; decide
    have hs1 : shumakovichSign rightHandedTrefoilPDCode trefoilTraversal 1 = 1 := by
      rw [hsgn_mk 1 1 4 rfl rfl]; decide
    have hs2 : shumakovichSign rightHandedTrefoilPDCode trefoilTraversal 2 = -1 := by
      rw [hsgn_mk 2 5 2 rfl rfl]; decide
    have hb0 : rightHandedTrefoilPDCode.crossingTurn (trefoilTraversal ⟨0, by omega⟩).1 =
        PDCode.crossingSlotEquiv 3 (0, 0) := by
      change rightHandedTrefoilPDCode.crossingTurn (PDCode.crossingSlotEquiv 3 (0, 2)) = _
      rw [← hcr 0 2, PDCode.crossing_apply, PDCode.crossingTurn_crossing,
        PDCode.oppositeCrossingSlot_apply, hcr]; rfl
    rw [hs0, hs1, hs2, hind 0, hind 1, hind 2, hb0,
      rightHandedTrefoilPDCode_edgePair_apply, hp00,
      hface_tbl 0 0, hface_tbl 2 3, trefoilWindingNum_apply, trefoilWindingNum_apply]
    norm_num
  refine ⟨hwn, hgt, hjm, hjp, hst, ?_, ?_⟩
  · -- Direct same-face clasp: `p = (0, 1)`, `q = (0, 0)` bordering `F 0`
    let p := PDCode.crossingSlotEquiv 3 (0, 1)
    let q := PDCode.crossingSlotEquiv 3 (0, 0)
    have hqp : q ≠ p := fun h => absurd ((PDCode.crossingSlotEquiv 3).injective h) (by decide)
    have hqe : q ≠ rightHandedTrefoilPDCode.edgePair.val p := by
      rw [rightHandedTrefoilPDCode_edgePair_apply, hp01]
      intro h; exact absurd ((PDCode.crossingSlotEquiv 3).injective h) (by decide)
    have hface : rightHandedTrefoilPDCode.toPDCode.face (rightHandedTrefoilPDCode.edgePair.val p) =
        rightHandedTrefoilPDCode.toPDCode.face q := by
      rw [rightHandedTrefoilPDCode_edgePair_apply, hp01, hface_tbl 2 2, hface_tbl 0 0]
    have hdir :
        rightHandedTrefoilPDCode.orientation p = rightHandedTrefoilPDCode.orientation q := by
      rw [rightHandedTrefoilPDCode_orientation_crossing,
        rightHandedTrefoilPDCode_orientation_crossing]; rfl
    exact ⟨p, q, hqp, hqe, hface, hdir,
      arnoldJPlus_insertClasp_direct rightHandedTrefoilPDCode trefoilWindingNum
        p q true hqp hqe hface hwn hdir,
      arnoldJMinus_insertClasp_direct rightHandedTrefoilPDCode trefoilWindingNum
        p q true hqp hqe hface hwn hdir⟩
  · -- Inverse same-face clasp: `p = (0, 2)`, `q = (2, 1)` bordering `F 1`
    let p := PDCode.crossingSlotEquiv 3 (0, 2)
    let q := PDCode.crossingSlotEquiv 3 (2, 1)
    have hqp : q ≠ p := fun h => absurd ((PDCode.crossingSlotEquiv 3).injective h) (by decide)
    have hqe : q ≠ rightHandedTrefoilPDCode.edgePair.val p := by
      rw [rightHandedTrefoilPDCode_edgePair_apply, hp02]
      intro h; exact absurd ((PDCode.crossingSlotEquiv 3).injective h) (by decide)
    have hface : rightHandedTrefoilPDCode.toPDCode.face (rightHandedTrefoilPDCode.edgePair.val p) =
        rightHandedTrefoilPDCode.toPDCode.face q := by
      rw [rightHandedTrefoilPDCode_edgePair_apply, hp02, hface_tbl 1 1, hface_tbl 2 1]
    have hinv :
        rightHandedTrefoilPDCode.orientation p ≠ rightHandedTrefoilPDCode.orientation q := by
      rw [rightHandedTrefoilPDCode_orientation_crossing,
        rightHandedTrefoilPDCode_orientation_crossing]; decide
    exact ⟨p, q, hqp, hqe, hface, hinv,
      arnoldJPlus_insertClasp_inverse rightHandedTrefoilPDCode trefoilWindingNum
        p q true hqp hqe hface hwn hinv,
      arnoldJMinus_insertClasp_inverse rightHandedTrefoilPDCode trefoilWindingNum
        p q true hqp hqe hface hwn hinv⟩

end
end PaperLib.KnotTheory.BKLDowkerPolyak
