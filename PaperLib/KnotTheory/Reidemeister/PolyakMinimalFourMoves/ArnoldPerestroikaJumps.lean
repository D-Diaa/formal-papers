/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.Region.Clasp
public import PaperLib.KnotTheory.Reidemeister.PolyakMinimalFourMoves.ArnoldCurveInvariants
public import TauCeti.KnotTheory.PDCode.Oriented.ClaspInsertion

import PaperLib.KnotTheory.PDCode.Region.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.PDCode.Oriented.Component

/-!
# Arnold Self-Tangency Perestroika Jump Laws

This module proves the exact jump identities for V. I. Arnold's `(J⁺, J⁻, St)` invariants
(formalized via the Viro–Shumakovich formulas in `ArnoldCurveInvariants.lean`) directly under
same-face clasp insertions (`TauCeti.OrientedPDCode.insertClasp`):
* Direct self-tangency (`D.orientation p = D.orientation q`): `ΔJ⁺ = +2`, `ΔJ⁻ = 0`, `ΔSt = 0`.
* Inverse self-tangency (`D.orientation p ≠ D.orientation q`): `ΔJ⁺ = 0`, `ΔJ⁻ = -2`, `ΔSt = 0`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BKLDowkerPolyak.insertClaspWindingNum`

## Main results

* `PaperLib.KnotTheory.BKLDowkerPolyak.isAlexanderNumbering_insertClaspWindingNum`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldJMinus_insertClasp_direct`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldJPlus_insertClasp_direct`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldJMinus_insertClasp_inverse`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldJPlus_insertClasp_inverse`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldSt_insertClasp_eq`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldSt_insertClasp`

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

/-! ### 1. Same-Face Clasp Insertion (Direct and Inverse Self-Tangency Births) -/

section ClaspInsertion

variable {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
  (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
  (hface : D.toPDCode.face (D.edgePair.val p) = D.toPDCode.face q)

/-- Winding numbering induced on `D.insertClasp p q b hqp hqe` from `lam` when `p` and `q` border
the same face (`D.toPDCode.face (D.edgePair.val p) = D.toPDCode.face q`). Both split copies of the
shared face inherit `k = lam (face q)`, while the new bigon face receives `k` (direct
self-tangency, `D.orientation p = D.orientation q`) or `k ± 2` (inverse self-tangency). -/
noncomputable def insertClaspWindingNum :
    (D.insertClasp p q b hqp hqe).toPDCode.Face → ℤ :=
  fun f =>
    let k := lam (D.toPDCode.face q)
    match (D.insertClaspSameFaceEquiv p q b hqp hqe hface).symm f with
    | none =>
        if D.orientation p = D.orientation q then k
        else if D.orientation p then k + 2 else k - 2
    | some none => k
    | some (some f₀) => lam f₀

/-- Value of `insertClaspWindingNum` on the newly enclosed bigon face (`none`). -/
theorem insertClaspWindingNum_none :
    insertClaspWindingNum D lam p q b hqp hqe hface
        (D.insertClaspSameFaceEquiv p q b hqp hqe hface none) =
      if D.orientation p = D.orientation q then lam (D.toPDCode.face q)
      else if D.orientation p then lam (D.toPDCode.face q) + 2
      else lam (D.toPDCode.face q) - 2 := by
  simp only [insertClaspWindingNum, Equiv.symm_apply_apply]

/-- Value of `insertClaspWindingNum` on the split half of the shared face (`some none`). -/
theorem insertClaspWindingNum_some_none :
    insertClaspWindingNum D lam p q b hqp hqe hface
        (D.insertClaspSameFaceEquiv p q b hqp hqe hface (some none)) =
      lam (D.toPDCode.face q) := by
  simp only [insertClaspWindingNum, Equiv.symm_apply_apply]

/-- Value of `insertClaspWindingNum` on an original face `f₀` (`some (some f₀)`). -/
@[simp] theorem insertClaspWindingNum_some_some (f₀ : D.toPDCode.Face) :
    insertClaspWindingNum D lam p q b hqp hqe hface
        (D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some f₀))) =
      lam f₀ := by
  simp only [insertClaspWindingNum, Equiv.symm_apply_apply]

private theorem insertClaspWindingNum_old_emb (x : Fin (4 * n)) :
    insertClaspWindingNum D lam p q b hqp hqe hface
        ((D.insertClasp p q b hqp hqe).toPDCode.face
          (PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl x))))) =
      lam (D.toPDCode.face x) := by
  by_cases hx : D.toPDCode.face x = D.toPDCode.face q
  · let c := PDCode.faceCast (D.toPDCode_insertClasp p q b hqp hqe).symm
    have hsp := D.toPDCode.insertClaspSameFace_old_split p q b hqp hqe hface hx
    rcases hsp with h1 | h2
    · have h1' : (D.insertClasp p q b hqp hqe).toPDCode.face
          (PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl x)))) =
          D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some (D.toPDCode.face q))) := by
        rw [D.insertClaspSameFaceEquiv_some_some_self p q b hqp hqe hface]
        simpa [c, PDCode.faceCast_face] using congrArg c h1
      rw [h1', insertClaspWindingNum_some_some, hx]
    · have h2' : (D.insertClasp p q b hqp hqe).toPDCode.face
          (PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl x)))) =
          D.insertClaspSameFaceEquiv p q b hqp hqe hface (some none) := by
        rw [D.insertClaspSameFaceEquiv_some_none p q b hqp hqe hface]
        simpa [c, PDCode.faceCast_face] using congrArg c h2
      rw [h2', insertClaspWindingNum_some_none, hx]
  · rw [← D.insertClaspSameFaceEquiv_some_some_of_ne p q b hqp hqe hface hx,
      insertClaspWindingNum_some_some]

private theorem insertClasp_crossing_castSucc_castSucc (i : Fin n) (s : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing i.castSucc.castSucc s =
      PDCode.halfEdgeSuccEquiv (n + 1)
        (.inl (PDCode.halfEdgeSuccEquiv n (.inl (D.crossing i s)))) := by
  rw [PDCode.crossing_apply, OrientedPDCode.toPDCode_insertClasp]
  have h1 : PDCode.crossingSlotEquiv (n + 2) (i.castSucc.castSucc, s) =
      PDCode.halfEdgeSuccEquiv (n + 1)
        (.inl (PDCode.halfEdgeSuccEquiv n (.inl (PDCode.crossingSlotEquiv n (i, s))))) := by
    apply Fin.ext
    simp [PDCode.crossingSlotEquiv_apply_val, PDCode.halfEdgeSuccEquiv_apply_inl_val]
  rw [h1]
  exact D.toPDCode.insertClasp_crossing_castSucc_castSucc p q b hqp hqe i s

private theorem insertClasp_crossing_c1 (s : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc s =
      PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inr s))) := by
  rw [PDCode.crossing_apply, OrientedPDCode.toPDCode_insertClasp]
  have h1 : PDCode.crossingSlotEquiv (n + 2) ((Fin.last n).castSucc, s) =
      PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inr s))) := by
    apply Fin.ext
    simp [PDCode.halfEdgeSuccEquiv_apply_inl_val, PDCode.halfEdgeSuccEquiv_apply_inr_val]
  rw [h1]
  exact D.toPDCode.insertClasp_crossing_castSucc_last p q b hqp hqe s

private theorem insertClasp_crossing_c2 (s : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) s =
      PDCode.halfEdgeSuccEquiv (n + 1) (.inr s) := by
  rw [PDCode.crossing_apply, OrientedPDCode.toPDCode_insertClasp]
  have h1 : PDCode.crossingSlotEquiv (n + 2) (Fin.last (n + 1), s) =
      PDCode.halfEdgeSuccEquiv (n + 1) (.inr s) := by
    apply Fin.ext
    simp [PDCode.halfEdgeSuccEquiv_apply_inr_val]
  rw [h1]
  exact D.toPDCode.insertClasp_crossing_last p q b hqp hqe s

private theorem leftInSlot_insertClasp_old (i : Fin n) :
    (D.insertClasp p q b hqp hqe).leftInSlot i.castSucc.castSucc = D.leftInSlot i := by
  rw [OrientedPDCode.leftInSlot_def, OrientedPDCode.leftInSlot_def,
    insertClasp_crossing_castSucc_castSucc, insertClasp_crossing_castSucc_castSucc,
    OrientedPDCode.orientation_insertClasp_inl_inl, OrientedPDCode.orientation_insertClasp_inl_inl]

private theorem crossingAlexIndex_insertClasp_old (i : Fin n) :
    crossingAlexIndex (D.insertClasp p q b hqp hqe)
        (insertClaspWindingNum D lam p q b hqp hqe hface) i.castSucc.castSucc =
      crossingAlexIndex D lam i := by
  rw [crossingAlexIndex_def, crossingAlexIndex_def, leftInSlot_insertClasp_old,
    insertClasp_crossing_castSucc_castSucc, insertClaspWindingNum_old_emb]

private theorem insertClaspWindingNum_new_slots :
    let D' := D.insertClasp p q b hqp hqe
    let lam' := insertClaspWindingNum D lam p q b hqp hqe hface
    let k := lam (D.toPDCode.face q)
    let big := if D.orientation p = D.orientation q then k
      else if D.orientation p then k + 2 else k - 2
    lam' (D'.toPDCode.face (D'.crossing (Fin.last n).castSucc 0)) = k ∧
    lam' (D'.toPDCode.face (D'.crossing (Fin.last n).castSucc 1)) =
      lam (D.toPDCode.face (D.edgePair.val q)) ∧
    lam' (D'.toPDCode.face (D'.crossing (Fin.last n).castSucc 2)) = big ∧
    lam' (D'.toPDCode.face (D'.crossing (Fin.last n).castSucc 3)) = lam (D.toPDCode.face p) ∧
    lam' (D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) 0)) = big ∧
    lam' (D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) 1)) =
      lam (D.toPDCode.face (D.edgePair.val q)) ∧
    lam' (D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) 2)) = k ∧
    lam' (D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) 3)) = lam (D.toPDCode.face p) := by
  intro D' lam' k big
  dsimp only [D', lam', k, big]
  let c := PDCode.faceCast (D.toPDCode_insertClasp p q b hqp hqe).symm
  have hsl := D.toPDCode.face_insertClasp_new_slots p q b hqp hqe
  have hcast_eq : ∀ (x y : Fin (4 * (n + 2))),
      (D.toPDCode.insertClasp p q b hqp hqe).face x =
        (D.toPDCode.insertClasp p q b hqp hqe).face y →
      (D.insertClasp p q b hqp hqe).toPDCode.face x =
        (D.insertClasp p q b hqp hqe).toPDCode.face y := fun x y h => by
    simpa [c] using congrArg c h
  have hcr_eq : ∀ (i : Fin (n + 2)) (s : Fin 4),
      (D.toPDCode.insertClasp p q b hqp hqe).crossing i s =
        (D.insertClasp p q b hqp hqe).crossing i s := fun i s => by
    rw [PDCode.crossing_apply, PDCode.crossing_apply, OrientedPDCode.toPDCode_insertClasp]
  have hbig_eq : (D.insertClasp p q b hqp hqe).toPDCode.face
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 2) =
      D.insertClaspSameFaceEquiv p q b hqp hqe hface none :=
    (D.insertClaspSameFaceEquiv_none p q b hqp hqe hface).symm
  have hc10 := hcast_eq _ _ hsl.1
  have hc11 := hcast_eq _ _ hsl.2.1
  have hc13 := hcast_eq _ _ hsl.2.2.2.1
  have hc20 := hcast_eq _ _ (hsl.2.2.2.2.1.trans hsl.2.2.1.symm)
  have hc21 := hcast_eq _ _ hsl.2.2.2.2.2.1
  have hc22 := hcast_eq _ _ hsl.2.2.2.2.2.2.1
  have hc23 := hcast_eq _ _ hsl.2.2.2.2.2.2.2
  simp only [hcr_eq] at hc10 hc11 hc13 hc20 hc21 hc22 hc23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc10, insertClaspWindingNum_old_emb]
  · rw [hc11, insertClaspWindingNum_old_emb]
  · rw [hbig_eq, insertClaspWindingNum_none]
  · rw [hc13, insertClaspWindingNum_old_emb]
  · rw [hc20, hbig_eq, insertClaspWindingNum_none]
  · rw [hc21, insertClaspWindingNum_old_emb]
  · rw [hc22, insertClaspWindingNum_old_emb, hface]
  · rw [hc23, insertClaspWindingNum_old_emb]

/-- The induced winding numbering `insertClaspWindingNum` on `D.insertClasp p q b hqp hqe` is a
valid `OrientedPDCode.IsAlexanderNumbering` whenever `lam` is an Alexander numbering on `D`. -/
theorem isAlexanderNumbering_insertClaspWindingNum (hlam : D.IsAlexanderNumbering lam) :
    (D.insertClasp p q b hqp hqe).IsAlexanderNumbering
      (insertClaspWindingNum D lam p q b hqp hqe hface) := by
  let D' := D.insertClasp p q b hqp hqe
  let lam' := insertClaspWindingNum D lam p q b hqp hqe hface
  have hlam' := (OrientedPDCode.isAlexanderNumbering_iff D lam).mp hlam
  rw [OrientedPDCode.isAlexanderNumbering_iff]
  intro h
  obtain ⟨z, rfl⟩ := D'.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv (n + 2)).surjective z
  rw [← PDCode.crossing_apply]
  have hf_step (j : Fin (n + 2)) (t : Fin 4) :
      D'.toPDCode.face (D'.edgePair.val (D'.crossing j t)) =
        D'.toPDCode.face (D'.crossing j (t - 1)) := by
    have hfp : D'.toPDCode.facePerm (D'.crossing j (t - 1)) =
        D'.edgePair.val (D'.crossing j ((t - 1) + 1)) := by
      rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
    have ht : (t - 1) + 1 = t := by abel
    rw [ht] at hfp
    rw [← hfp, PDCode.face_facePerm]
  rw [hf_step]
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i₀ => ?_) j) i
  · -- Crossing `Fin.last (n + 1)`
    have hns := insertClaspWindingNum_new_slots D lam p q b hqp hqe hface
    dsimp only at hns
    dsimp only [D', lam']
    have hp := hlam' p; rw [hface] at hp
    have hq := hlam' q
    have hori (t : Fin 4) : (D.insertClasp p q b hqp hqe).orientation
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) t) =
        ![!D.orientation q, !D.orientation p, D.orientation q, D.orientation p] t := by
      rw [insertClasp_crossing_c2, OrientedPDCode.orientation_insertClasp_inr]
    rw [hori]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [Fin.reduceSub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hns.2.2.2.2.1, hns.2.2.2.2.2.1, hns.2.2.2.2.2.2.1, hns.2.2.2.2.2.2.2] <;>
      cases hop : D.orientation p <;> cases hoq : D.orientation q <;>
      simp only [hop, hoq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_true, Bool.not_false] at hp hq ⊢ <;> omega
  · -- Crossing `(Fin.last n).castSucc`
    have hns := insertClaspWindingNum_new_slots D lam p q b hqp hqe hface
    dsimp only at hns
    dsimp only [D', lam']
    have hp := hlam' p; rw [hface] at hp
    have hq := hlam' q
    have hori (t : Fin 4) : (D.insertClasp p q b hqp hqe).orientation
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc t) =
        ![!D.orientation p, !D.orientation q, D.orientation p, D.orientation q] t := by
      rw [insertClasp_crossing_c1, OrientedPDCode.orientation_insertClasp_inl_inr]
    rw [hori]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [Fin.reduceSub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hns.1, hns.2.1, hns.2.2.1, hns.2.2.2.1] <;>
      cases hop : D.orientation p <;> cases hoq : D.orientation q <;>
      simp only [hop, hoq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_true, Bool.not_false] at hp hq ⊢ <;> omega
  · -- Old crossing `i₀.castSucc.castSucc`
    rw [insertClasp_crossing_castSucc_castSucc, insertClasp_crossing_castSucc_castSucc,
      insertClaspWindingNum_old_emb, insertClaspWindingNum_old_emb,
      OrientedPDCode.orientation_insertClasp_inl_inl]
    have hfp : D.toPDCode.face (D.crossing i₀ (s - 1)) =
        D.toPDCode.face (D.edgePair.val (D.crossing i₀ s)) := by
      have h1 : D.toPDCode.facePerm (D.crossing i₀ (s - 1)) =
          D.edgePair.val (D.crossing i₀ ((s - 1) + 1)) := by
        rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      rw [show (s - 1) + 1 = s by abel] at h1
      rw [← h1, PDCode.face_facePerm]
    rw [hfp]; exact hlam' (D.crossing i₀ s)

/-- Both new crossings created by a same-face clasp insertion have equal Viro–Alexander index:
`k = lam (face q)` for a direct self-tangency, and `k ± 1` for an inverse self-tangency. -/
theorem crossingAlexIndex_insertClasp_new (hlam : D.IsAlexanderNumbering lam) :
    let D' := D.insertClasp p q b hqp hqe
    let lam' := insertClaspWindingNum D lam p q b hqp hqe hface
    let k := lam (D.toPDCode.face q)
    let ind : ℤ := if D.orientation p = D.orientation q then k
      else if D.orientation p then k + 1 else k - 1
    crossingAlexIndex D' lam' (Fin.last n).castSucc = ind ∧
    crossingAlexIndex D' lam' (Fin.last (n + 1)) = ind := by
  intro D' lam' k ind
  dsimp only [D', lam', k, ind]
  have hns := insertClaspWindingNum_new_slots D lam p q b hqp hqe hface
  dsimp only at hns
  have hlam' := (OrientedPDCode.isAlexanderNumbering_iff D lam).mp hlam
  have hp := hlam' p; rw [hface] at hp
  have hq := hlam' q
  have hori1 (t : Fin 4) : (D.insertClasp p q b hqp hqe).orientation
      ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc t) =
      ![!D.orientation p, !D.orientation q, D.orientation p, D.orientation q] t := by
    rw [insertClasp_crossing_c1, OrientedPDCode.orientation_insertClasp_inl_inr]
  have hori2 (t : Fin 4) : (D.insertClasp p q b hqp hqe).orientation
      ((D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) t) =
      ![!D.orientation q, !D.orientation p, D.orientation q, D.orientation p] t := by
    rw [insertClasp_crossing_c2, OrientedPDCode.orientation_insertClasp_inr]
  constructor
  · rw [crossingAlexIndex_def, OrientedPDCode.leftInSlot_def, hori1 0, hori1 1]
    cases hop : D.orientation p <;> cases hoq : D.orientation q <;>
      simp only [hop, hoq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one,
        hns.1, hns.2.1, hns.2.2.1, hns.2.2.2.1] at hp hq ⊢ <;> omega
  · rw [crossingAlexIndex_def, OrientedPDCode.leftInSlot_def, hori2 0, hori2 1]
    cases hop : D.orientation p <;> cases hoq : D.orientation q <;>
      simp only [hop, hoq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one,
        hns.2.2.2.2.1, hns.2.2.2.2.2.1, hns.2.2.2.2.2.2.1, hns.2.2.2.2.2.2.2]
        at hp hq ⊢ <;> omega

private theorem arnoldJMinus_insertClasp_diff (hlam : D.IsAlexanderNumbering lam) :
    let D' := D.insertClasp p q b hqp hqe
    let lam' := insertClaspWindingNum D lam p q b hqp hqe hface
    arnoldJMinus D' lam' - arnoldJMinus D lam =
      if D.orientation p = D.orientation q then 0 else -2 := by
  intro D' lam'
  dsimp only [D', lam']
  rw [arnoldJMinus_def, arnoldJMinus_def]
  have hface_sum :
      (∑ f : (D.insertClasp p q b hqp hqe).toPDCode.Face,
          (insertClaspWindingNum D lam p q b hqp hqe hface f) ^ 2) =
        (if D.orientation p = D.orientation q then lam (D.toPDCode.face q)
          else if D.orientation p then lam (D.toPDCode.face q) + 2
          else lam (D.toPDCode.face q) - 2) ^ 2 +
        (lam (D.toPDCode.face q)) ^ 2 +
        ∑ f : D.toPDCode.Face, (lam f) ^ 2 := by
    rw [← Equiv.sum_comp (D.insertClaspSameFaceEquiv p q b hqp hqe hface),
      Fintype.sum_option, Fintype.sum_option, insertClaspWindingNum_none,
      insertClaspWindingNum_some_none]
    simp only [insertClaspWindingNum_some_some]
    ring
  have hcr_sum :
      (∑ i : Fin (n + 2),
          (crossingAlexIndex (D.insertClasp p q b hqp hqe)
            (insertClaspWindingNum D lam p q b hqp hqe hface) i) ^ 2) =
        (∑ i : Fin n, (crossingAlexIndex D lam i) ^ 2) +
        (crossingAlexIndex (D.insertClasp p q b hqp hqe)
          (insertClaspWindingNum D lam p q b hqp hqe hface) (Fin.last n).castSucc) ^ 2 +
        (crossingAlexIndex (D.insertClasp p q b hqp hqe)
          (insertClaspWindingNum D lam p q b hqp hqe hface) (Fin.last (n + 1))) ^ 2 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [crossingAlexIndex_insertClasp_old]
  obtain ⟨hc1, hc2⟩ := crossingAlexIndex_insertClasp_new D lam p q b hqp hqe hface hlam
  rw [hface_sum, hcr_sum, hc1, hc2]
  cases hop : D.orientation p <;> cases hoq : D.orientation q <;> simp <;> ring

/-- **Direct self-tangency birth preserves `J⁻`**
(`ΔJ⁻ = 0` when `D.orientation p = D.orientation q`). -/
theorem arnoldJMinus_insertClasp_direct (hlam : D.IsAlexanderNumbering lam)
    (hdir : D.orientation p = D.orientation q) :
    arnoldJMinus (D.insertClasp p q b hqp hqe)
      (insertClaspWindingNum D lam p q b hqp hqe hface) - arnoldJMinus D lam = 0 := by
  have h := arnoldJMinus_insertClasp_diff D lam p q b hqp hqe hface hlam
  simpa [hdir] using h

/-- **Direct self-tangency birth increments `J⁺` by `+2`** (`ΔJ⁺ = +2`). -/
theorem arnoldJPlus_insertClasp_direct (hlam : D.IsAlexanderNumbering lam)
    (hdir : D.orientation p = D.orientation q) :
    arnoldJPlus (D.insertClasp p q b hqp hqe)
      (insertClaspWindingNum D lam p q b hqp hqe hface) - arnoldJPlus D lam = 2 := by
  have h := arnoldJMinus_insertClasp_direct D lam p q b hqp hqe hface hlam hdir
  rw [arnoldJPlus_def, arnoldJPlus_def]; push_cast; linarith

/-- **Inverse self-tangency birth decrements `J⁻` by `-2`**
(`ΔJ⁻ = -2` when `D.orientation p ≠ D.orientation q`). -/
theorem arnoldJMinus_insertClasp_inverse (hlam : D.IsAlexanderNumbering lam)
    (hinv : D.orientation p ≠ D.orientation q) :
    arnoldJMinus (D.insertClasp p q b hqp hqe)
      (insertClaspWindingNum D lam p q b hqp hqe hface) - arnoldJMinus D lam = -2 := by
  have h := arnoldJMinus_insertClasp_diff D lam p q b hqp hqe hface hlam
  simpa [hinv] using h

/-- **Inverse self-tangency birth preserves `J⁺`** (`ΔJ⁺ = 0`). -/
theorem arnoldJPlus_insertClasp_inverse (hlam : D.IsAlexanderNumbering lam)
    (hinv : D.orientation p ≠ D.orientation q) :
    arnoldJPlus (D.insertClasp p q b hqp hqe)
      (insertClaspWindingNum D lam p q b hqp hqe hface) - arnoldJPlus D lam = 0 := by
  have h := arnoldJMinus_insertClasp_inverse D lam p q b hqp hqe hface hlam hinv
  rw [arnoldJPlus_def, arnoldJPlus_def]; push_cast; linarith

private theorem finRotate_val_eq_add_one {m : ℕ} {x : Fin m}
    (hx : (finRotate m x : ℕ) ≠ 0) :
    (finRotate m x : ℕ) = (x : ℕ) + 1 := by
  cases m with
  | zero => exact Fin.elim0 x
  | succ m =>
    have hlt : (x : ℕ) < m + 1 := x.isLt
    by_cases hm0 : m = 0
    · subst hm0
      have hx0 : x = 0 := Fin.ext (by omega)
      subst hx0
      exact absurd (by decide : (finRotate 1 0 : ℕ) = 0) hx
    · have h1v : ((1 : Fin (m + 1)) : ℕ) = 1 := by
        change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases hlast : (x : ℕ) = m
      · exfalso; apply hx
        simp only [finRotate_apply, Fin.val_add, hlast, h1v, Nat.mod_self]
      · simp only [finRotate_apply, Fin.val_add, h1v]
        exact Nat.mod_eq_of_lt (by omega)

/-- For any Gauss traversal `e'` of `D' = D.insertClasp p q b hqp hqe` whose basepoint `e' 0` does
not lie at either of the two new clasp crossings, the two new crossings have opposite Shumakovich
signs (`ε(c₁) + ε(c₂) = 0`), so their contributions to `arnoldSt` cancel identically. -/
theorem shumakovichSign_insertClasp_new_add_eq_zero
    (e' : Fin (2 * (n + 2)) ≃
      {h : Fin (4 * (n + 2)) // (D.insertClasp p q b hqp hqe).orientation h = true})
    (he' : IsGaussTraversal (D.insertClasp p q b hqp hqe) e')
    (hbase : ∀ s : Fin 4,
      (e' ⟨0, by omega⟩).1 ≠ (D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc s ∧
      (e' ⟨0, by omega⟩).1 ≠ (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) s) :
    shumakovichSign (D.insertClasp p q b hqp hqe) e' (Fin.last n).castSucc +
      shumakovichSign (D.insertClasp p q b hqp hqe) e' (Fin.last (n + 1)) = 0 := by
  let D' := D.insertClasp p q b hqp hqe
  have hc1 (s : Fin 4) : D'.crossing (Fin.last n).castSucc s =
      PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inr s))) :=
    insertClasp_crossing_c1 D p q b hqp hqe s
  have hc2 (s : Fin 4) : D'.crossing (Fin.last (n + 1)) s =
      PDCode.halfEdgeSuccEquiv (n + 1) (.inr s) :=
    insertClasp_crossing_c2 D p q b hqp hqe s
  have hbig_pair1 : D'.edgePair.val (D'.crossing (Fin.last n).castSucc 3) =
      D'.crossing (Fin.last (n + 1)) 0 := by
    rw [hc1, hc2]; change (D.insertClasp p q b hqp hqe).toPDCode.edgePair.val _ = _
    rw [OrientedPDCode.toPDCode_insertClasp]
    exact D.toPDCode.insertClasp_edgePair_inl_inr_three p q b hqp hqe
  have hbig_pair2 : D'.edgePair.val (D'.crossing (Fin.last (n + 1)) 1) =
      D'.crossing (Fin.last n).castSucc 2 := by
    rw [hc1, hc2]; change (D.insertClasp p q b hqp hqe).toPDCode.edgePair.val _ = _
    rw [OrientedPDCode.toPDCode_insertClasp]
    exact D.toPDCode.insertClasp_edgePair_inr_one p q b hqp hqe
  have hbig_pair1' : D'.edgePair.val (D'.crossing (Fin.last (n + 1)) 0) =
      D'.crossing (Fin.last n).castSucc 3 := by
    rw [← hbig_pair1, D'.edgePair.prop.apply_apply]
  have hbig_pair2' : D'.edgePair.val (D'.crossing (Fin.last n).castSucc 2) =
      D'.crossing (Fin.last (n + 1)) 1 := by
    rw [← hbig_pair2, D'.edgePair.prop.apply_apply]
  have hcp_val (x : {h : Fin (4 * (n + 2)) // D'.orientation h = true}) :
      (D'.componentPermOutgoing x).1 = D'.crossingTurn (D'.edgePair.val x.1) := by
    have h1 : (D'.componentPermOutgoing x).1 = D'.toPDCode.componentPerm x.1 := by
      rw [OrientedPDCode.componentPermOutgoing_apply]
    rw [h1, PDCode.componentPerm_apply]
  have hct (j : Fin (n + 2)) (t : Fin 4) :
      D'.crossingTurn (D'.crossing j t) = D'.crossing j (t + 2) := by
    rw [PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply]
  have hadj_ord : ∀ a b c d : ℕ, b = a + 1 → d = c + 1 → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ((a < c) ↔ (b < d)) ∧ ((a < d) ↔ (b < c)) := by
    intro a b c d hb hd h1 h2 h3 h4; constructor <;> omega
  have hstep_c1 (x : {h : Fin (4 * (n + 2)) // D'.orientation h = true}) (t : Fin 4)
      (ht : D'.orientation (D'.crossing (Fin.last n).castSucc t) = true)
      (hxy : D'.componentPermOutgoing x = ⟨D'.crossing (Fin.last n).castSucc t, ht⟩) :
      (e'.symm ⟨D'.crossing (Fin.last n).castSucc t, ht⟩ : ℕ) = (e'.symm x : ℕ) + 1 := by
    have hrot : finRotate (2 * (n + 2)) (e'.symm x) =
        e'.symm ⟨D'.crossing (Fin.last n).castSucc t, ht⟩ := by
      apply e'.injective
      rw [(isGaussTraversal_iff D' e').mp he', Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]
    rw [← hrot]; apply finRotate_val_eq_add_one; intro h0
    have heq : (⟨D'.crossing (Fin.last n).castSucc t, ht⟩ :
        {h : Fin (4 * (n + 2)) // D'.orientation h = true}) = e' ⟨0, by omega⟩ := by
      rw [← Equiv.apply_symm_apply e' ⟨D'.crossing (Fin.last n).castSucc t, ht⟩, ← hrot]
      exact congrArg e' (Fin.ext h0)
    exact (hbase t).1 (congrArg Subtype.val heq).symm
  have hstep_c2 (x : {h : Fin (4 * (n + 2)) // D'.orientation h = true}) (t : Fin 4)
      (ht : D'.orientation (D'.crossing (Fin.last (n + 1)) t) = true)
      (hxy : D'.componentPermOutgoing x = ⟨D'.crossing (Fin.last (n + 1)) t, ht⟩) :
      (e'.symm ⟨D'.crossing (Fin.last (n + 1)) t, ht⟩ : ℕ) = (e'.symm x : ℕ) + 1 := by
    have hrot : finRotate (2 * (n + 2)) (e'.symm x) =
        e'.symm ⟨D'.crossing (Fin.last (n + 1)) t, ht⟩ := by
      apply e'.injective
      rw [(isGaussTraversal_iff D' e').mp he', Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]
    rw [← hrot]; apply finRotate_val_eq_add_one; intro h0
    have heq : (⟨D'.crossing (Fin.last (n + 1)) t, ht⟩ :
        {h : Fin (4 * (n + 2)) // D'.orientation h = true}) = e' ⟨0, by omega⟩ := by
      rw [← Equiv.apply_symm_apply e' ⟨D'.crossing (Fin.last (n + 1)) t, ht⟩, ← hrot]
      exact congrArg e' (Fin.ext h0)
    exact (hbase t).2 (congrArg Subtype.val heq).symm
  have hori1 (t : Fin 4) : D'.orientation (D'.crossing (Fin.last n).castSucc t) =
      ![!D.orientation p, !D.orientation q, D.orientation p, D.orientation q] t := by
    rw [hc1, OrientedPDCode.orientation_insertClasp_inl_inr]
  have hori2 (t : Fin 4) : D'.orientation (D'.crossing (Fin.last (n + 1)) t) =
      ![!D.orientation q, !D.orientation p, D.orientation q, D.orientation p] t := by
    rw [hc2, OrientedPDCode.orientation_insertClasp_inr]
  have hne_cross (s t : Fin 4) :
      D'.crossing (Fin.last n).castSucc s ≠ D'.crossing (Fin.last (n + 1)) t := by
    intro h; rw [PDCode.crossing_apply, PDCode.crossing_apply] at h
    have h1 := congrArg Prod.fst
      ((PDCode.crossingSlotEquiv (n + 2)).injective (D'.halfEdge.injective h))
    exact Fin.castSucc_ne_last (Fin.last n) h1
  have hne_slot (j : Fin (n + 2)) {s t : Fin 4} (hst : s ≠ t) :
      D'.crossing j s ≠ D'.crossing j t := by
    intro h; rw [PDCode.crossing_apply, PDCode.crossing_apply] at h
    exact hst (congrArg Prod.snd
      ((PDCode.crossingSlotEquiv (n + 2)).injective (D'.halfEdge.injective h)))
  have hne_idx : ∀ x y : {h : Fin (4 * (n + 2)) // D'.orientation h = true},
      x.1 ≠ y.1 → (e'.symm x : ℕ) ≠ (e'.symm y : ℕ) := fun x y hxy h =>
    hxy (congrArg Subtype.val (e'.symm.injective (Fin.ext h)))
  have hss_eq (j : Fin (n + 2)) (s2 s1 : Fin 4)
      (hs2 : D'.leftInSlot j + 2 = s2) (hs1 : D'.leftInSlot j + 1 = s1)
      (h2 : D'.orientation (D'.crossing j s2) = true)
      (h1 : D'.orientation (D'.crossing j s1) = true) :
      shumakovichSign D' e' j =
        if (e'.symm ⟨D'.crossing j s2, h2⟩ : ℕ) <
            (e'.symm ⟨D'.crossing j s1, h1⟩ : ℕ) then 1 else -1 := by
    rw [shumakovichSign_def]
    have heq2 : (⟨D'.crossing j (D'.leftInSlot j + 2),
        D'.orientation_leftInSlot_add_two j⟩ :
        {h : Fin (4 * (n + 2)) // D'.orientation h = true}) = ⟨D'.crossing j s2, h2⟩ :=
      Subtype.ext (congrArg (D'.crossing j) hs2)
    have heq1 : (⟨D'.crossing j (D'.leftInSlot j + 1),
        D'.orientation_leftInSlot_add_one j⟩ :
        {h : Fin (4 * (n + 2)) // D'.orientation h = true}) = ⟨D'.crossing j s1, h1⟩ :=
      Subtype.ext (congrArg (D'.crossing j) hs1)
    rw [heq2, heq1]
  have hslot1 : D'.leftInSlot (Fin.last n).castSucc =
      match !D.orientation p, !D.orientation q with
      | false, true => 0 | false, false => 1 | true, false => 2 | true, true => 3 := by
    rw [OrientedPDCode.leftInSlot_def, hori1 0, hori1 1]; rfl
  have hslot2 : D'.leftInSlot (Fin.last (n + 1)) =
      match !D.orientation q, !D.orientation p with
      | false, true => 0 | false, false => 1 | true, false => 2 | true, true => 3 := by
    rw [OrientedPDCode.leftInSlot_def, hori2 0, hori2 1]; rfl
  cases hop : D.orientation p <;> cases hoq : D.orientation q
  · have hs1 : D'.leftInSlot (Fin.last n).castSucc = 3 := by simp [hslot1, hop, hoq]
    have hs2 : D'.leftInSlot (Fin.last (n + 1)) = 3 := by simp [hslot2, hop, hoq]
    have h10 : D'.orientation (D'.crossing (Fin.last n).castSucc 0) = true := by
      rw [hori1]; simp [hop]
    have h11 : D'.orientation (D'.crossing (Fin.last n).castSucc 1) = true := by
      rw [hori1]; simp [hoq]
    have h20 : D'.orientation (D'.crossing (Fin.last (n + 1)) 0) = true := by
      rw [hori2]; simp [hoq]
    have h21 : D'.orientation (D'.crossing (Fin.last (n + 1)) 1) = true := by
      rw [hori2]; simp [hop]
    have ha : (e'.symm ⟨D'.crossing (Fin.last n).castSucc 1, h11⟩ : ℕ) =
        (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 0, h20⟩ : ℕ) + 1 :=
      hstep_c1 _ 1 h11 (Subtype.ext (by rw [hcp_val, hbig_pair1', hct]; rfl))
    have hb : (e'.symm ⟨D'.crossing (Fin.last n).castSucc 0, h10⟩ : ℕ) =
        (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 1, h21⟩ : ℕ) + 1 :=
      hstep_c1 _ 0 h10 (Subtype.ext (by rw [hcp_val, hbig_pair2, hct]; rfl))
    have hord := (hadj_ord _ _ _ _ ha hb
      (hne_idx _ _ (hne_slot _ (by decide))) (hne_idx _ _ (hne_cross 0 0).symm)
      (hne_idx _ _ (hne_cross 1 1)) (hne_idx _ _ (hne_slot _ (by decide)))).1
    have hne1 : (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 0, h20⟩ : ℕ) ≠
        (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 1, h21⟩ : ℕ) :=
      hne_idx _ _ (hne_slot _ (by decide))
    rw [hss_eq _ 1 0 (by rw [hs1]; rfl) (by rw [hs1]; rfl) h11 h10,
      hss_eq _ 1 0 (by rw [hs2]; rfl) (by rw [hs2]; rfl) h21 h20]
    split_ifs <;> omega
  · have hs1 : D'.leftInSlot (Fin.last n).castSucc = 2 := by simp [hslot1, hop, hoq]
    have hs2 : D'.leftInSlot (Fin.last (n + 1)) = 0 := by simp [hslot2, hop, hoq]
    have h10 : D'.orientation (D'.crossing (Fin.last n).castSucc 0) = true := by
      rw [hori1]; simp [hop]
    have h13 : D'.orientation (D'.crossing (Fin.last n).castSucc 3) = true := by
      rw [hori1]; simp [hoq]
    have h21 : D'.orientation (D'.crossing (Fin.last (n + 1)) 1) = true := by
      rw [hori2]; simp [hop]
    have h22 : D'.orientation (D'.crossing (Fin.last (n + 1)) 2) = true := by
      rw [hori2]; simp [hoq]
    have ha : (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 2, h22⟩ : ℕ) =
        (e'.symm ⟨D'.crossing (Fin.last n).castSucc 3, h13⟩ : ℕ) + 1 :=
      hstep_c2 _ 2 h22 (Subtype.ext (by rw [hcp_val, hbig_pair1, hct]; rfl))
    have hb : (e'.symm ⟨D'.crossing (Fin.last n).castSucc 0, h10⟩ : ℕ) =
        (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 1, h21⟩ : ℕ) + 1 :=
      hstep_c1 _ 0 h10 (Subtype.ext (by rw [hcp_val, hbig_pair2, hct]; rfl))
    have hord := (hadj_ord _ _ _ _ ha hb
      (hne_idx _ _ (hne_cross 3 1)) (hne_idx _ _ (hne_slot _ (by decide)))
      (hne_idx _ _ (hne_slot _ (by decide))) (hne_idx _ _ (hne_cross 0 2).symm)).2
    have hne1 : (e'.symm ⟨D'.crossing (Fin.last n).castSucc 3, h13⟩ : ℕ) ≠
        (e'.symm ⟨D'.crossing (Fin.last n).castSucc 0, h10⟩ : ℕ) :=
      hne_idx _ _ (hne_slot _ (by decide))
    rw [hss_eq _ 0 3 (by rw [hs1]; rfl) (by rw [hs1]; rfl) h10 h13,
      hss_eq _ 2 1 (by rw [hs2]; rfl) (by rw [hs2]; rfl) h22 h21]
    split_ifs <;> omega
  · have hs1 : D'.leftInSlot (Fin.last n).castSucc = 0 := by simp [hslot1, hop, hoq]
    have hs2 : D'.leftInSlot (Fin.last (n + 1)) = 2 := by simp [hslot2, hop, hoq]
    have h11 : D'.orientation (D'.crossing (Fin.last n).castSucc 1) = true := by
      rw [hori1]; simp [hoq]
    have h12 : D'.orientation (D'.crossing (Fin.last n).castSucc 2) = true := by
      rw [hori1]; simp [hop]
    have h20 : D'.orientation (D'.crossing (Fin.last (n + 1)) 0) = true := by
      rw [hori2]; simp [hoq]
    have h23 : D'.orientation (D'.crossing (Fin.last (n + 1)) 3) = true := by
      rw [hori2]; simp [hop]
    have ha : (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 3, h23⟩ : ℕ) =
        (e'.symm ⟨D'.crossing (Fin.last n).castSucc 2, h12⟩ : ℕ) + 1 :=
      hstep_c2 _ 3 h23 (Subtype.ext (by rw [hcp_val, hbig_pair2', hct]; rfl))
    have hb : (e'.symm ⟨D'.crossing (Fin.last n).castSucc 1, h11⟩ : ℕ) =
        (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 0, h20⟩ : ℕ) + 1 :=
      hstep_c1 _ 1 h11 (Subtype.ext (by rw [hcp_val, hbig_pair1', hct]; rfl))
    have hord := (hadj_ord _ _ _ _ ha hb
      (hne_idx _ _ (hne_cross 2 0)) (hne_idx _ _ (hne_slot _ (by decide)))
      (hne_idx _ _ (hne_slot _ (by decide))) (hne_idx _ _ (hne_cross 1 3).symm)).2
    have hne1 : (e'.symm ⟨D'.crossing (Fin.last n).castSucc 2, h12⟩ : ℕ) ≠
        (e'.symm ⟨D'.crossing (Fin.last n).castSucc 1, h11⟩ : ℕ) :=
      hne_idx _ _ (hne_slot _ (by decide))
    rw [hss_eq _ 2 1 (by rw [hs1]; rfl) (by rw [hs1]; rfl) h12 h11,
      hss_eq _ 0 3 (by rw [hs2]; rfl) (by rw [hs2]; rfl) h20 h23]
    split_ifs <;> omega
  · have hs1 : D'.leftInSlot (Fin.last n).castSucc = 1 := by simp [hslot1, hop, hoq]
    have hs2 : D'.leftInSlot (Fin.last (n + 1)) = 1 := by simp [hslot2, hop, hoq]
    have h12 : D'.orientation (D'.crossing (Fin.last n).castSucc 2) = true := by
      rw [hori1]; simp [hop]
    have h13 : D'.orientation (D'.crossing (Fin.last n).castSucc 3) = true := by
      rw [hori1]; simp [hoq]
    have h22 : D'.orientation (D'.crossing (Fin.last (n + 1)) 2) = true := by
      rw [hori2]; simp [hoq]
    have h23 : D'.orientation (D'.crossing (Fin.last (n + 1)) 3) = true := by
      rw [hori2]; simp [hop]
    have ha : (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 3, h23⟩ : ℕ) =
        (e'.symm ⟨D'.crossing (Fin.last n).castSucc 2, h12⟩ : ℕ) + 1 :=
      hstep_c2 _ 3 h23 (Subtype.ext (by rw [hcp_val, hbig_pair2', hct]; rfl))
    have hb : (e'.symm ⟨D'.crossing (Fin.last (n + 1)) 2, h22⟩ : ℕ) =
        (e'.symm ⟨D'.crossing (Fin.last n).castSucc 3, h13⟩ : ℕ) + 1 :=
      hstep_c2 _ 2 h22 (Subtype.ext (by rw [hcp_val, hbig_pair1, hct]; rfl))
    have hord := (hadj_ord _ _ _ _ ha hb
      (hne_idx _ _ (hne_slot _ (by decide))) (hne_idx _ _ (hne_cross 2 2))
      (hne_idx _ _ (hne_cross 3 3).symm) (hne_idx _ _ (hne_slot _ (by decide)))).1
    have hne1 : (e'.symm ⟨D'.crossing (Fin.last n).castSucc 2, h12⟩ : ℕ) ≠
        (e'.symm ⟨D'.crossing (Fin.last n).castSucc 3, h13⟩ : ℕ) :=
      hne_idx _ _ (hne_slot _ (by decide))
    rw [hss_eq _ 3 2 (by rw [hs1]; rfl) (by rw [hs1]; rfl) h13 h12,
      hss_eq _ 3 2 (by rw [hs2]; rfl) (by rw [hs2]; rfl) h23 h22]
    split_ifs <;> omega

/-- **Invariance of `St` under same-face self-tangency births (`insertClasp`)**: if `e'` is any
Gauss traversal of `D' = D.insertClasp p q b hqp hqe` whose basepoint lies outside the two new
crossings and agrees with `e` on old crossing visit order and basepoint arc, then
`arnoldSt D' lam' e' = arnoldSt D lam e` (both direct and inverse self-tangency give `ΔSt = 0`). -/
theorem arnoldSt_insertClasp_eq (hlam : D.IsAlexanderNumbering lam) (hn : 0 < n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (e' : Fin (2 * (n + 2)) ≃
      {h : Fin (4 * (n + 2)) // (D.insertClasp p q b hqp hqe).orientation h = true})
    (he' : IsGaussTraversal (D.insertClasp p q b hqp hqe) e')
    (hbase : ∀ s : Fin 4,
      (e' ⟨0, by omega⟩).1 ≠ (D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc s ∧
      (e' ⟨0, by omega⟩).1 ≠ (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) s)
    (hold : ∀ i : Fin n,
      shumakovichSign (D.insertClasp p q b hqp hqe) e' i.castSucc.castSucc =
        shumakovichSign D e i)
    (hbase_eq : (e' ⟨0, by omega⟩).1 =
      PDCode.halfEdgeSuccEquiv (n + 1)
        (.inl (PDCode.halfEdgeSuccEquiv n (.inl (e ⟨0, by omega⟩).1)))) :
    arnoldSt (D.insertClasp p q b hqp hqe)
        (insertClaspWindingNum D lam p q b hqp hqe hface) e' (by omega) -
      arnoldSt D lam e hn = 0 := by
  rw [arnoldSt_def, arnoldSt_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hsum_old : (∑ i : Fin n,
      shumakovichSign (D.insertClasp p q b hqp hqe) e' i.castSucc.castSucc *
      crossingAlexIndex (D.insertClasp p q b hqp hqe)
        (insertClaspWindingNum D lam p q b hqp hqe hface) i.castSucc.castSucc) =
      ∑ i : Fin n, shumakovichSign D e i * crossingAlexIndex D lam i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hold i, crossingAlexIndex_insertClasp_old]
  obtain ⟨hc1, hc2⟩ := crossingAlexIndex_insertClasp_new D lam p q b hqp hqe hface hlam
  have hsign_new := shumakovichSign_insertClasp_new_add_eq_zero D p q b hqp hqe e' he' hbase
  obtain ⟨z, hz⟩ := D.halfEdge.surjective (e ⟨0, by omega⟩).1
  obtain ⟨⟨i₀, s₀⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
  rw [← PDCode.crossing_apply] at hz
  have hb0_old : D.crossingTurn (e ⟨0, by omega⟩).1 = D.crossing i₀ (s₀ + 2) := by
    rw [← hz, PDCode.crossing_apply, PDCode.crossingTurn_crossing,
      PDCode.oppositeCrossingSlot_apply]
  have hb0_new : (D.insertClasp p q b hqp hqe).crossingTurn (e' ⟨0, by omega⟩).1 =
      (D.insertClasp p q b hqp hqe).crossing i₀.castSucc.castSucc (s₀ + 2) := by
    rw [hbase_eq, ← hz, ← insertClasp_crossing_castSucc_castSucc D p q b hqp hqe,
      PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply]
  have hf_b0_new : insertClaspWindingNum D lam p q b hqp hqe hface
        ((D.insertClasp p q b hqp hqe).toPDCode.face
          ((D.insertClasp p q b hqp hqe).crossingTurn (e' ⟨0, by omega⟩).1)) =
      lam (D.toPDCode.face (D.crossingTurn (e ⟨0, by omega⟩).1)) := by
    rw [hb0_new, hb0_old, insertClasp_crossing_castSucc_castSucc, insertClaspWindingNum_old_emb]
  have hf_ep_new : insertClaspWindingNum D lam p q b hqp hqe hface
        ((D.insertClasp p q b hqp hqe).toPDCode.face
          ((D.insertClasp p q b hqp hqe).edgePair.val
            ((D.insertClasp p q b hqp hqe).crossingTurn (e' ⟨0, by omega⟩).1))) =
      lam (D.toPDCode.face (D.edgePair.val (D.crossingTurn (e ⟨0, by omega⟩).1))) := by
    have hstep' : (D.insertClasp p q b hqp hqe).toPDCode.face
          ((D.insertClasp p q b hqp hqe).edgePair.val
            ((D.insertClasp p q b hqp hqe).crossing i₀.castSucc.castSucc (s₀ + 2))) =
        (D.insertClasp p q b hqp hqe).toPDCode.face
          ((D.insertClasp p q b hqp hqe).crossing i₀.castSucc.castSucc (s₀ + 1)) := by
      have hfp : (D.insertClasp p q b hqp hqe).toPDCode.facePerm
            ((D.insertClasp p q b hqp hqe).crossing i₀.castSucc.castSucc (s₀ + 1)) =
          (D.insertClasp p q b hqp hqe).edgePair.val
            ((D.insertClasp p q b hqp hqe).crossing i₀.castSucc.castSucc ((s₀ + 1) + 1)) := by
        rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      rw [show (s₀ + 1) + 1 = s₀ + 2 by abel] at hfp; rw [← hfp, PDCode.face_facePerm]
    have hstep : D.toPDCode.face (D.edgePair.val (D.crossing i₀ (s₀ + 2))) =
        D.toPDCode.face (D.crossing i₀ (s₀ + 1)) := by
      have hfp : D.toPDCode.facePerm (D.crossing i₀ (s₀ + 1)) =
          D.edgePair.val (D.crossing i₀ ((s₀ + 1) + 1)) := by
        rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      rw [show (s₀ + 1) + 1 = s₀ + 2 by abel] at hfp; rw [← hfp, PDCode.face_facePerm]
    rw [hb0_new, hb0_old, hstep', hstep, insertClasp_crossing_castSucc_castSucc,
      insertClaspWindingNum_old_emb]
  rw [hsum_old, hc1, hc2, hf_b0_new, hf_ep_new]
  have hcancel :
      shumakovichSign (D.insertClasp p q b hqp hqe) e' (Fin.last n).castSucc *
        (if D.orientation p = D.orientation q then lam (D.toPDCode.face q)
          else if D.orientation p then lam (D.toPDCode.face q) + 1
          else lam (D.toPDCode.face q) - 1) +
      shumakovichSign (D.insertClasp p q b hqp hqe) e' (Fin.last (n + 1)) *
        (if D.orientation p = D.orientation q then lam (D.toPDCode.face q)
          else if D.orientation p then lam (D.toPDCode.face q) + 1
          else lam (D.toPDCode.face q) - 1) = 0 := by rw [← add_mul, hsign_new, zero_mul]
  linarith

/-- **Unconditional invariance of `St` under same-face self-tangency births (`insertClasp`)**:
for any Gauss traversals `e` of `D` and `e'` of `D' = D.insertClasp p q b hqp hqe`,
`arnoldSt D' lam' e' = arnoldSt D lam e` (both direct and inverse self-tangency give `ΔSt = 0`). -/
theorem arnoldSt_insertClasp (hlam : D.IsAlexanderNumbering lam) (hn : 0 < n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (he : IsGaussTraversal D e)
    (e' : Fin (2 * (n + 2)) ≃
      {h : Fin (4 * (n + 2)) // (D.insertClasp p q b hqp hqe).orientation h = true})
    (he' : IsGaussTraversal (D.insertClasp p q b hqp hqe) e') :
    arnoldSt (D.insertClasp p q b hqp hqe)
        (insertClaspWindingNum D lam p q b hqp hqe hface) e' (by omega) -
      arnoldSt D lam e hn = 0 := by
  let D' := D.insertClasp p q b hqp hqe
  let emb : Fin (4 * n) → Fin (4 * (n + 2)) :=
    fun x => PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl x)))
  let embOut : {h : Fin (4 * n) // D.orientation h = true} →
      {h : Fin (4 * (n + 2)) // D'.orientation h = true} :=
    fun x => ⟨emb x.1, by rw [OrientedPDCode.orientation_insertClasp_inl_inl]; exact x.2⟩
  let u0 : {h : Fin (4 * (n + 2)) // D'.orientation h = true} := embOut (e ⟨0, by omega⟩)
  let : NeZero (2 * (n + 2)) := ⟨by omega⟩
  have hrot_pow_zero : ∀ m : ℕ, (hm : m < 2 * (n + 2)) →
      ((finRotate (2 * (n + 2))) ^ m) ⟨0, by omega⟩ = ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      ext; simp only [finRotate_apply, Fin.val_add]
      have h1v : ((1 : Fin (2 * (n + 2))) : ℕ) = 1 := by
        change 1 % (2 * (n + 2)) = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [h1v, Nat.mod_eq_of_lt hm]
  have his_pow : ∀ m : ℕ, IsGaussTraversal D' (((finRotate (2 * (n + 2))) ^ m).trans e') := by
    intro m; induction m with
    | zero =>
      have h1 : ((finRotate (2 * (n + 2))) ^ 0).trans e' = e' := by ext i; simp
      rw [h1]; exact he'
    | succ m ih =>
      have htrans : ((finRotate (2 * (n + 2))) ^ (m + 1)).trans e' =
          (finRotate (2 * (n + 2))).trans (((finRotate (2 * (n + 2))) ^ m).trans e') := by
        ext i; simp [pow_succ, Equiv.Perm.mul_apply]
      rw [htrans]; exact isGaussTraversal_rotate ih
  let k₀ : Fin (2 * (n + 2)) := e'.symm u0
  let e₁' : Fin (2 * (n + 2)) ≃ {h : Fin (4 * (n + 2)) // D'.orientation h = true} :=
    ((finRotate (2 * (n + 2))) ^ k₀.val).trans e'
  have he₁' : IsGaussTraversal D' e₁' := his_pow k₀.val
  have he₁'_0 : e₁' ⟨0, by omega⟩ = u0 := by
    simp only [e₁', Equiv.trans_apply, hrot_pow_zero k₀.val k₀.isLt]
    exact Equiv.apply_symm_apply e' u0
  rw [arnoldSt_eq_of_isGaussTraversal D' _
    (isAlexanderNumbering_insertClaspWindingNum D lam p q b hqp hqe hface hlam) he' he₁'
    (by omega)]
  have hemb_ne_c1 (x : Fin (4 * n)) (s : Fin 4) :
      emb x ≠ D'.crossing (Fin.last n).castSucc s := by
    rw [insertClasp_crossing_c1]; intro h
    have h2 := (PDCode.halfEdgeSuccEquiv n).injective
      (Sum.inl.inj ((PDCode.halfEdgeSuccEquiv (n + 1)).injective h))
    cases h2
  have hemb_ne_c2 (x : Fin (4 * n)) (s : Fin 4) :
      emb x ≠ D'.crossing (Fin.last (n + 1)) s := by
    rw [insertClasp_crossing_c2]; intro h
    have h1 := (PDCode.halfEdgeSuccEquiv (n + 1)).injective h; cases h1
  have hbase : ∀ s : Fin 4,
      (e₁' ⟨0, by omega⟩).1 ≠ D'.crossing (Fin.last n).castSucc s ∧
      (e₁' ⟨0, by omega⟩).1 ≠ D'.crossing (Fin.last (n + 1)) s := by
    intro s; rw [he₁'_0]; exact ⟨hemb_ne_c1 _ s, hemb_ne_c2 _ s⟩
  have hct_emb (y : Fin (4 * n)) : D'.crossingTurn (emb y) = emb (D.crossingTurn y) := by
    obtain ⟨z, rfl⟩ := D.halfEdge.surjective y
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    rw [← PDCode.crossing_apply]; dsimp only [emb]
    rw [← insertClasp_crossing_castSucc_castSucc D p q b hqp hqe,
      PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply,
      insertClasp_crossing_castSucc_castSucc]
    congr 2; symm
    rw [PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply]
  have hcp_val (x : {h : Fin (4 * (n + 2)) // D'.orientation h = true}) :
      (D'.componentPermOutgoing x).1 = D'.crossingTurn (D'.edgePair.val x.1) := by
    have h1 : (D'.componentPermOutgoing x).1 = D'.toPDCode.componentPerm x.1 := by
      rw [OrientedPDCode.componentPermOutgoing_apply]
    rw [h1, PDCode.componentPerm_apply]
  have hcpD_val (x : {h : Fin (4 * n) // D.orientation h = true}) :
      (D.componentPermOutgoing x).1 = D.crossingTurn (D.edgePair.val x.1) := by
    have h1 : (D.componentPermOutgoing x).1 = D.toPDCode.componentPerm x.1 := by
      rw [OrientedPDCode.componentPermOutgoing_apply]
    rw [h1, PDCode.componentPerm_apply]
  have hct' (j : Fin (n + 2)) (t : Fin 4) :
      D'.crossingTurn (D'.crossing j t) = D'.crossing j (t + 2) := by
    rw [PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply]
  have hstep_ne0 (a b : {h : Fin (4 * (n + 2)) // D'.orientation h = true})
      (hb : b ≠ u0) (hab : D'.componentPermOutgoing a = b) :
      (e₁'.symm b : ℕ) = (e₁'.symm a : ℕ) + 1 := by
    have hrot : finRotate (2 * (n + 2)) (e₁'.symm a) = e₁'.symm b := by
      apply e₁'.injective
      rw [(isGaussTraversal_iff D' e₁').mp he₁', Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hab]
    rw [← hrot]; apply finRotate_val_eq_add_one; intro h0
    apply hb
    rw [← Equiv.apply_symm_apply e₁' b, ← hrot,
      show finRotate (2 * (n + 2)) (e₁'.symm a) = ⟨0, by omega⟩ from Fin.ext h0, he₁'_0]
  have hmono_step : ∀ j : ℕ, (hj : j + 1 < 2 * n) →
      (e₁'.symm (embOut (e ⟨j, by omega⟩)) : ℕ) <
        (e₁'.symm (embOut (e ⟨j + 1, hj⟩)) : ℕ) := by
    intro j hj
    let : NeZero (2 * n) := ⟨by omega⟩
    let x := e ⟨j, by omega⟩; let y := e ⟨j + 1, hj⟩
    have hy_eq : y = D.componentPermOutgoing x := by
      have hrot : finRotate (2 * n) ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by
        ext; simp only [finRotate_apply, Fin.val_add]
        have h1v : ((1 : Fin (2 * n)) : ℕ) = 1 := by
          change 1 % (2 * n) = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1v, Nat.mod_eq_of_lt hj]
      change e ⟨j + 1, hj⟩ = D.componentPermOutgoing (e ⟨j, by omega⟩)
      rw [← hrot]; exact (isGaussTraversal_iff D e).mp he ⟨j, by omega⟩
    have hy_ne0 : embOut y ≠ u0 := fun heq => by
      have h2 : y.1 = (e ⟨0, by omega⟩).1 := Sum.inl.inj ((PDCode.halfEdgeSuccEquiv n).injective
        (Sum.inl.inj ((PDCode.halfEdgeSuccEquiv (n + 1)).injective (congrArg Subtype.val heq))))
      have h3 : (⟨j + 1, hj⟩ : Fin (2 * n)) = ⟨0, by omega⟩ := e.injective (Subtype.ext h2)
      have h4 := congrArg Fin.val h3; dsimp at h4; omega
    have hdetour (m₁ m₂ : {h : Fin (4 * (n + 2)) // D'.orientation h = true})
        (hm₁ : m₁ ≠ u0) (hm₂ : m₂ ≠ u0)
        (h1 : D'.componentPermOutgoing (embOut x) = m₁)
        (h2 : D'.componentPermOutgoing m₁ = m₂)
        (h3 : D'.componentPermOutgoing m₂ = embOut y) :
        (e₁'.symm (embOut x) : ℕ) < (e₁'.symm (embOut y) : ℕ) := by
      have s1 := hstep_ne0 _ _ hm₁ h1; have s2 := hstep_ne0 _ _ hm₂ h2
      have s3 := hstep_ne0 _ _ hy_ne0 h3; omega
    have hep' : ∀ z, D'.edgePair.val z = (D.toPDCode.insertClasp p q b hqp hqe).edgePair.val z :=
      fun z => by
        change (D.insertClasp p q b hqp hqe).toPDCode.edgePair.val z = _
        rw [OrientedPDCode.toPDCode_insertClasp]
    by_cases hxp : x.1 = p
    · have hop : D.orientation p = true := hxp ▸ x.2
      refine hdetour ⟨D'.crossing (Fin.last n).castSucc 2, by
          rw [insertClasp_crossing_c1, OrientedPDCode.orientation_insertClasp_inl_inr]; exact hop⟩
        ⟨D'.crossing (Fin.last (n + 1)) 3, by
          rw [insertClasp_crossing_c2, OrientedPDCode.orientation_insertClasp_inr]; exact hop⟩
        (fun h => hemb_ne_c1 _ 2 (congrArg Subtype.val h).symm)
        (fun h => hemb_ne_c2 _ 3 (congrArg Subtype.val h).symm) ?_ ?_ ?_
      · apply Subtype.ext; rw [hcp_val]
        change D'.crossingTurn (D'.edgePair.val (emb x.1)) = D'.crossing (Fin.last n).castSucc 2
        rw [hxp, hep', D.toPDCode.insertClasp_edgePair_inl_inl_self p q b hqp hqe,
          ← insertClasp_crossing_c1 D p q b hqp hqe, hct']; rfl
      · apply Subtype.ext; rw [hcp_val]
        change D'.crossingTurn (D'.edgePair.val (D'.crossing (Fin.last n).castSucc 2)) =
          D'.crossing (Fin.last (n + 1)) 3
        rw [insertClasp_crossing_c1, hep', D.toPDCode.insertClasp_edgePair_inl_inr_two
          p q b hqp hqe, ← insertClasp_crossing_c2 D p q b hqp hqe, hct']; rfl
      · apply Subtype.ext; rw [hcp_val]
        change D'.crossingTurn (D'.edgePair.val (D'.crossing (Fin.last (n + 1)) 3)) = emb y.1
        rw [insertClasp_crossing_c2, hep', D.toPDCode.insertClasp_edgePair_inr_three p q b hqp hqe,
          show PDCode.halfEdgeSuccEquiv (n + 1)
            (.inl (PDCode.halfEdgeSuccEquiv n (.inl (D.edgePair.val p)))) =
            emb (D.edgePair.val p) from rfl, hct_emb, ← hxp, ← hcpD_val, ← hy_eq]
    · by_cases hxep : x.1 = D.edgePair.val p
      · have hop : D.orientation p = false := by
          have h1 := x.2; rw [hxep, D.orientation_edgePair] at h1
          cases h2 : D.orientation p <;> simp_all
        refine hdetour ⟨D'.crossing (Fin.last (n + 1)) 1, by
            rw [insertClasp_crossing_c2, OrientedPDCode.orientation_insertClasp_inr]; simp [hop]⟩
          ⟨D'.crossing (Fin.last n).castSucc 0, by
            rw [insertClasp_crossing_c1, OrientedPDCode.orientation_insertClasp_inl_inr]
            simp [hop]⟩
          (fun h => hemb_ne_c2 _ 1 (congrArg Subtype.val h).symm)
          (fun h => hemb_ne_c1 _ 0 (congrArg Subtype.val h).symm) ?_ ?_ ?_
        · apply Subtype.ext; rw [hcp_val]
          change D'.crossingTurn (D'.edgePair.val (emb x.1)) = D'.crossing (Fin.last (n + 1)) 1
          rw [hxep, hep', D.toPDCode.insertClasp_edgePair_inl_inl_apply_self p q b hqp hqe,
            ← insertClasp_crossing_c2 D p q b hqp hqe, hct']; rfl
        · apply Subtype.ext; rw [hcp_val]
          change D'.crossingTurn (D'.edgePair.val (D'.crossing (Fin.last (n + 1)) 1)) = _
          rw [insertClasp_crossing_c2, hep', D.toPDCode.insertClasp_edgePair_inr_one p q b hqp hqe,
            ← insertClasp_crossing_c1 D p q b hqp hqe, hct']; rfl
        · apply Subtype.ext; rw [hcp_val]
          change D'.crossingTurn (D'.edgePair.val (D'.crossing (Fin.last n).castSucc 0)) = emb y.1
          rw [insertClasp_crossing_c1, hep', D.toPDCode.insertClasp_edgePair_inl_inr_zero
            p q b hqp hqe, show PDCode.halfEdgeSuccEquiv (n + 1)
              (.inl (PDCode.halfEdgeSuccEquiv n (.inl p))) = emb p from rfl, hct_emb,
            show p = D.edgePair.val x.1 by rw [hxep, D.edgePair.prop.apply_apply],
            ← hcpD_val, ← hy_eq]
      · by_cases hxq : x.1 = q
        · have hoq : D.orientation q = true := hxq ▸ x.2
          refine hdetour ⟨D'.crossing (Fin.last n).castSucc 3, by
              rw [insertClasp_crossing_c1, OrientedPDCode.orientation_insertClasp_inl_inr]
              exact hoq⟩
            ⟨D'.crossing (Fin.last (n + 1)) 2, by
              rw [insertClasp_crossing_c2, OrientedPDCode.orientation_insertClasp_inr]; exact hoq⟩
            (fun h => hemb_ne_c1 _ 3 (congrArg Subtype.val h).symm)
            (fun h => hemb_ne_c2 _ 2 (congrArg Subtype.val h).symm) ?_ ?_ ?_
          · apply Subtype.ext; rw [hcp_val]
            change D'.crossingTurn (D'.edgePair.val (emb x.1)) = D'.crossing (Fin.last n).castSucc 3
            rw [hxq, hep', D.toPDCode.insertClasp_edgePair_inl_inl_right p q b hqp hqe,
              ← insertClasp_crossing_c1 D p q b hqp hqe, hct']; rfl
          · apply Subtype.ext; rw [hcp_val]
            change D'.crossingTurn (D'.edgePair.val (D'.crossing (Fin.last n).castSucc 3)) = _
            rw [insertClasp_crossing_c1, hep', D.toPDCode.insertClasp_edgePair_inl_inr_three
              p q b hqp hqe, ← insertClasp_crossing_c2 D p q b hqp hqe, hct']; rfl
          · apply Subtype.ext; rw [hcp_val]
            change D'.crossingTurn (D'.edgePair.val (D'.crossing (Fin.last (n + 1)) 2)) = emb y.1
            rw [insertClasp_crossing_c2, hep', D.toPDCode.insertClasp_edgePair_inr_two
              p q b hqp hqe, show PDCode.halfEdgeSuccEquiv (n + 1)
                (.inl (PDCode.halfEdgeSuccEquiv n (.inl (D.edgePair.val q)))) =
                emb (D.edgePair.val q) from rfl, hct_emb, ← hxq, ← hcpD_val, ← hy_eq]
        · by_cases hxeq : x.1 = D.edgePair.val q
          · have hoq : D.orientation q = false := by
              have h1 := x.2; rw [hxeq, D.orientation_edgePair] at h1
              cases h2 : D.orientation q <;> simp_all
            refine hdetour ⟨D'.crossing (Fin.last (n + 1)) 0, by
                rw [insertClasp_crossing_c2, OrientedPDCode.orientation_insertClasp_inr]
                simp [hoq]⟩
              ⟨D'.crossing (Fin.last n).castSucc 1, by
                rw [insertClasp_crossing_c1, OrientedPDCode.orientation_insertClasp_inl_inr]
                simp [hoq]⟩
              (fun h => hemb_ne_c2 _ 0 (congrArg Subtype.val h).symm)
              (fun h => hemb_ne_c1 _ 1 (congrArg Subtype.val h).symm) ?_ ?_ ?_
            · apply Subtype.ext; rw [hcp_val]
              change D'.crossingTurn (D'.edgePair.val (emb x.1)) = D'.crossing (Fin.last (n + 1)) 0
              rw [hxeq, hep', D.toPDCode.insertClasp_edgePair_inl_inl_apply_right p q b hqp hqe,
                ← insertClasp_crossing_c2 D p q b hqp hqe, hct']; rfl
            · apply Subtype.ext; rw [hcp_val]
              change D'.crossingTurn (D'.edgePair.val (D'.crossing (Fin.last (n + 1)) 0)) =
                D'.crossing (Fin.last n).castSucc 1
              rw [insertClasp_crossing_c2, hep', D.toPDCode.insertClasp_edgePair_inr_zero
                p q b hqp hqe, ← insertClasp_crossing_c1 D p q b hqp hqe, hct']; rfl
            · apply Subtype.ext; rw [hcp_val]
              change D'.crossingTurn (D'.edgePair.val (D'.crossing (Fin.last n).castSucc 1)) =
                emb y.1
              rw [insertClasp_crossing_c1, hep', D.toPDCode.insertClasp_edgePair_inl_inr_one
                p q b hqp hqe,
                show PDCode.halfEdgeSuccEquiv (n + 1)
                  (.inl (PDCode.halfEdgeSuccEquiv n (.inl q))) = emb q from rfl, hct_emb,
                show q = D.edgePair.val x.1 by rw [hxeq, D.edgePair.prop.apply_apply],
                ← hcpD_val, ← hy_eq]
          · have h1step : D'.componentPermOutgoing (embOut x) = embOut y := by
              apply Subtype.ext; rw [hcp_val]
              change D'.crossingTurn (D'.edgePair.val (emb x.1)) = emb y.1
              rw [hep', D.toPDCode.insertClasp_edgePair_inl_inl_of_ne p q b hqp hqe
                hxp hxep hxq hxeq,
                show PDCode.halfEdgeSuccEquiv (n + 1)
                  (.inl (PDCode.halfEdgeSuccEquiv n (.inl (D.edgePair.val x.1)))) =
                  emb (D.edgePair.val x.1) from rfl, hct_emb, ← hcpD_val, ← hy_eq]
            have s1 := hstep_ne0 _ _ hy_ne0 h1step
            change (e₁'.symm (embOut x) : ℕ) < (e₁'.symm (embOut y) : ℕ); omega
  have hmono : ∀ a b : Fin (2 * n), (a : ℕ) < (b : ℕ) →
      (e₁'.symm (embOut (e a)) : ℕ) < (e₁'.symm (embOut (e b)) : ℕ) := by
    intro a b hab; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have hind : ∀ k : ℕ, (hk : a.val + k < 2 * n) →
        (e₁'.symm (embOut (e a)) : ℕ) ≤ (e₁'.symm (embOut (e ⟨a.val + k, hk⟩)) : ℕ) := by
      intro k; induction k with
      | zero => intro hk; rw [show (⟨a.val + 0, hk⟩ : Fin (2 * n)) = a from Fin.ext (by simp)]
      | succ k ih =>
        intro hk; exact le_of_lt (lt_of_le_of_lt (ih (by omega)) (hmono_step (a.val + k) hk))
    have hlt := lt_of_le_of_lt (hind d (by omega)) (hmono_step (a.val + d) (by omega))
    rwa [show (⟨a.val + d + 1, by omega⟩ : Fin (2 * n)) = b from
      Fin.ext (show a.val + d + 1 = b.val by omega)] at hlt
  have hold : ∀ i : Fin n, shumakovichSign D' e₁' i.castSucc.castSucc = shumakovichSign D e i := by
    intro i
    have hslot : D'.leftInSlot i.castSucc.castSucc = D.leftInSlot i :=
      leftInSlot_insertClasp_old D p q b hqp hqe i
    let u : {h : Fin (4 * n) // D.orientation h = true} :=
      ⟨D.crossing i (D.leftInSlot i + 2), D.orientation_leftInSlot_add_two i⟩
    let v : {h : Fin (4 * n) // D.orientation h = true} :=
      ⟨D.crossing i (D.leftInSlot i + 1), D.orientation_leftInSlot_add_one i⟩
    have hu' : (⟨D'.crossing i.castSucc.castSucc (D'.leftInSlot i.castSucc.castSucc + 2),
        D'.orientation_leftInSlot_add_two i.castSucc.castSucc⟩ :
        {h : Fin (4 * (n + 2)) // D'.orientation h = true}) = embOut u := Subtype.ext (by
      change D'.crossing i.castSucc.castSucc (D'.leftInSlot i.castSucc.castSucc + 2) = emb u.1
      rw [hslot, insertClasp_crossing_castSucc_castSucc])
    have hv' : (⟨D'.crossing i.castSucc.castSucc (D'.leftInSlot i.castSucc.castSucc + 1),
        D'.orientation_leftInSlot_add_one i.castSucc.castSucc⟩ :
        {h : Fin (4 * (n + 2)) // D'.orientation h = true}) = embOut v := Subtype.ext (by
      change D'.crossing i.castSucc.castSucc (D'.leftInSlot i.castSucc.castSucc + 1) = emb v.1
      rw [hslot, insertClasp_crossing_castSucc_castSucc])
    rw [shumakovichSign_def, shumakovichSign_def, hu', hv']
    have hiff : (e₁'.symm (embOut u) : ℕ) < (e₁'.symm (embOut v) : ℕ) ↔
        (e.symm u : ℕ) < (e.symm v : ℕ) := by
      constructor
      · intro hlt; by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · rw [e.symm.injective (Fin.ext heq).symm] at hlt; exact lt_irrefl _ hlt
        · have := hmono (e.symm v) (e.symm u) hgt
          simp only [Equiv.apply_symm_apply] at this; omega
      · intro hlt; simpa only [Equiv.apply_symm_apply] using hmono (e.symm u) (e.symm v) hlt
    simp only [hiff]; rfl
  exact arnoldSt_insertClasp_eq D lam p q b hqp hqe hface hlam hn e e₁' he₁' hbase hold
    (congrArg Subtype.val he₁'_0)

end ClaspInsertion

end
end PaperLib.KnotTheory.BKLDowkerPolyak
