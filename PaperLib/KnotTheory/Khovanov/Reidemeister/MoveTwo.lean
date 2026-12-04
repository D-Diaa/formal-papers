/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.TwoCrossingSquare
public import TauCeti.KnotTheory.PDCode.ClaspInsertion.Planar

/-!
# Reidemeister II Invariance of the Khovanov Bracket (Arc-Arc Clasp)

This module proves invariance of the Khovanov bracket in the homotopy category under the arc-arc
form of the second Reidemeister move (`PDCode.insertClasp`):
- `insertClaspBracketHomotopyIso`: `⟦D.insertClasp p q b⟧ʲ⟦1⟧ ≅ ⟦D⟧ʲ⁻¹`.

Choosing the over-strand crossing `c` with `overPair c = true` first and the remaining clasp
crossing `d = Fin.last n` second exhibits the Khovanov bracket as a 2×2 clasp square contracted
by `bracketHomotopyIsoOfClaspEq`.

## References

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, §5.2.
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, §3.5.2.
- D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications **16** (2007),
  no. 3, 243–255, Lemma 4.2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.PDCode

namespace PaperLib.KhovanovReidemeister

universe u

section Helpers

private abbrev pos {n : ℕ} (D : PDCode n) (y : Fin (4 * n)) : Fin n × Fin 4 :=
  (crossingSlotEquiv n).symm (D.halfEdge.symm y)

private abbrev liftPos {n : ℕ} (D : PDCode n) (y : Fin (4 * n)) : Fin (4 * (n + 1)) :=
  crossingSlotEquiv (n + 1) ((pos D y).1.castSucc, (pos D y).2)

private theorem crossing_pos {n : ℕ} (D : PDCode n) (y : Fin (4 * n)) :
    D.crossing (pos D y).1 (pos D y).2 = y := by
  simp [pos, crossing_apply]

private theorem crossingSlot_pos {n : ℕ} (D : PDCode n) (y : Fin (4 * n)) :
    crossingSlotEquiv n (pos D y) = D.halfEdge.symm y := by
  simp [pos]

private theorem ite_of_true {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_of_false {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

private theorem detachedCircleCount_overFalse_true {n : ℕ} (E : PDCode (n + 1)) (d : Fin (n + 1))
    (hover : E.overPair d = false) :
    E.detachedCircleCount d true =
      (if E.edgePair.val (E.crossing d 0) = E.crossing d 3 then 1 else 0) +
        if E.edgePair.val (E.crossing d 2) = E.crossing d 1 ∨
          E.edgePair.val (E.crossing d 2) = E.crossing d 0 ∧
            E.edgePair.val (E.crossing d 3) = E.crossing d 1 ∨
          E.edgePair.val (E.crossing d 2) = E.crossing d 3 ∧
            E.edgePair.val (E.crossing d 0) = E.crossing d 1
        then 1 else 0 := by
  rw [detachedCircleCount_eq, hover]
  have h0 : slotSmoothing (bif true then false else !false) 0 = 3 := by
    rw [Bool.cond_true, slotSmoothing_false]; decide
  have h2 : slotSmoothing (bif true then false else !false) 2 = 1 := by
    rw [Bool.cond_true, slotSmoothing_false]; decide
  rw [h0, h2]

private theorem detachedCircleCount_overFalse_false {n : ℕ} (E : PDCode (n + 1)) (d : Fin (n + 1))
    (hover : E.overPair d = false) :
    E.detachedCircleCount d false =
      (if E.edgePair.val (E.crossing d 0) = E.crossing d 1 then 1 else 0) +
        if E.edgePair.val (E.crossing d 2) = E.crossing d 3 ∨
          E.edgePair.val (E.crossing d 2) = E.crossing d 0 ∧
            E.edgePair.val (E.crossing d 1) = E.crossing d 3 ∨
          E.edgePair.val (E.crossing d 2) = E.crossing d 1 ∧
            E.edgePair.val (E.crossing d 0) = E.crossing d 3
        then 1 else 0 := by
  rw [detachedCircleCount_eq, hover]
  have h0 : slotSmoothing (bif false then false else !false) 0 = 1 := by
    rw [Bool.cond_false, Bool.not_false, slotSmoothing_true]; decide
  have h2 : slotSmoothing (bif false then false else !false) 2 = 3 := by
    rw [Bool.cond_false, Bool.not_false, slotSmoothing_true]; decide
  rw [h0, h2]

private theorem succAbove_castSucc_last_castSucc {n : ℕ} (i : Fin n) :
    (Fin.last n).castSucc.succAbove i.castSucc = i.castSucc.castSucc := by
  ext; simp [Fin.succAbove, Fin.lt_def]

private theorem succAbove_castSucc_last_last {n : ℕ} :
    (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
  ext; simp [Fin.succAbove]

private theorem succAbove_last_castSucc {n : ℕ} (i : Fin n) :
    (Fin.last (n + 1)).succAbove i.castSucc = i.castSucc.castSucc := by
  ext; simp [Fin.succAbove, Fin.lt_def]

private theorem succAbove_last_last {n : ℕ} :
    (Fin.last (n + 1)).succAbove (Fin.last n) = (Fin.last n).castSucc := by
  ext; simp [Fin.succAbove, Fin.lt_def]

private theorem succAbove_last_eq_castSucc {n : ℕ} (i : Fin n) :
    (Fin.last n).succAbove i = i.castSucc := by
  ext; simp [Fin.succAbove, Fin.lt_def]

private theorem relabel_halfEdge_symm_edgePair {n : ℕ} (D : PDCode n) (i : Fin n) (k : Fin 4) :
    (D.relabel D.halfEdge.symm (Equiv.refl _)).edgePair.val (crossingSlotEquiv n (i, k)) =
      D.halfEdge.symm (D.edgePair.val (D.crossing i k)) := by
  simp [relabel_edgePair, PerfectMatching.congr_val, crossing_apply]

private theorem resolveCrossing_edgePair_selfLoop {n : ℕ} (D : PDCode (n + 1)) (d : Fin (n + 1))
    (t : Bool) {i j : Fin n} {k l m₁ m₂ : Fin 4}
    (h₁ : D.edgePair.val (D.crossing (d.succAbove i) k) = D.crossing d m₁)
    (h₂ : D.edgePair.val
        (D.crossing d (slotSmoothing (bif t then D.overPair d else !D.overPair d) m₁)) =
      D.crossing d m₂)
    (h₃ : D.edgePair.val
        (D.crossing d (slotSmoothing (bif t then D.overPair d else !D.overPair d) m₂)) =
      D.crossing (d.succAbove j) l) :
    (D.resolveCrossing d t).edgePair.val (crossingSlotEquiv n (i, k)) =
      crossingSlotEquiv n (j, l) := by
  exact D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice d t h₁ h₂ h₃

end Helpers

/-! ### 1. Clasp insertion between two distinct arcs (`PDCode.insertClasp`) -/

section InsertClasp

private theorem insertClasp_crossing_old {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (i : Fin n) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing i.castSucc.castSucc k =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (D.crossing i k)))) := by
  simp [crossing_apply, crossingSlotEquiv_succ_castSucc]

private theorem insertClasp_crossing_first {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc k =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr k))) := by
  simp [crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last]

private theorem insertClasp_crossing_second {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) k =
      halfEdgeSuccEquiv (n + 1) (.inr k) := by
  simp [crossing_apply, crossingSlotEquiv_succ_last]

private theorem insertClasp_resolveB_old_true {n : ℕ} (D : PDCode n) (p q : Fin (4 * n))
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (i : Fin n) (k : Fin 4) :
    ((D.insertClasp p q true hqp hqe).resolveCrossing (Fin.last n).castSucc false).edgePair.val
        (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
      if D.crossing i k = p then crossingSlotEquiv (n + 1) (Fin.last n, 0)
      else if D.crossing i k = q then crossingSlotEquiv (n + 1) (Fin.last n, 1)
      else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (Fin.last n, 3)
      else if D.crossing i k = D.edgePair.val q then crossingSlotEquiv (n + 1) (Fin.last n, 2)
      else liftPos D (D.edgePair.val (D.crossing i k)) := by
  let D₁ := D.insertClasp p q true hqp hqe
  let c₁ : Fin (n + 2) := (Fin.last n).castSucc
  by_cases hp : D.crossing i k = p
  · simp only [hp, ↓reduceIte]
    refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ false (m := 0) ?_ ?_
    · rw [succAbove_castSucc_last_castSucc, insertClasp_crossing_old, hp,
        insertClasp_crossing_first]; simp [D₁]
    · rw [succAbove_castSucc_last_last, insertClasp_crossing_second]
      simp [D₁, c₁, Equiv.swap_apply_def]
  · simp only [hp, ↓reduceIte]; by_cases hq : D.crossing i k = q
    · simp only [hq, ↓reduceIte]
      refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ false (m := 1) ?_ ?_
      · rw [succAbove_castSucc_last_castSucc, insertClasp_crossing_old, hq,
          insertClasp_crossing_first]; simp [D₁]
      · rw [succAbove_castSucc_last_last, insertClasp_crossing_second]
        simp [D₁, c₁, Equiv.swap_apply_def]
    · simp only [hq, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
      · simp only [hdp, ↓reduceIte]
        refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ false ?_
        rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_last,
          insertClasp_crossing_old, hdp, insertClasp_crossing_second]; simp [D₁]
      · simp only [hdp, ↓reduceIte]; by_cases hdq : D.crossing i k = D.edgePair.val q
        · simp only [hdq, ↓reduceIte]
          refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ false ?_
          rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_last,
            insertClasp_crossing_old, hdq, insertClasp_crossing_second]; simp [D₁]
        · simp only [hdq, ↓reduceIte]
          refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ false ?_
          rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_castSucc,
            insertClasp_crossing_old, insertClasp_crossing_old, crossing_pos]
          exact D.insertClasp_edgePair_inl_inl_of_ne p q true hqp hqe hp hdp hq hdq

private theorem insertClasp_resolveB_eq {n : ℕ} (D : PDCode n) (p q : Fin (4 * n))
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    (D.insertClasp p q false hqp hqe).resolveCrossing (Fin.last (n + 1)) false =
      (D.insertClasp p q true hqp hqe).resolveCrossing (Fin.last n).castSucc false := by
  let D₁ := D.insertClasp p q true hqp hqe
  let D₂ := D.insertClasp p q false hqp hqe
  let c₁ : Fin (n + 2) := (Fin.last n).castSucc
  let c₂ : Fin (n + 2) := Fin.last (n + 1)
  let d : Fin (n + 1) := Fin.last n
  have hpe : D.edgePair.val p ≠ p := D.edgePair.apply_ne p
  have hqe' : D.edgePair.val q ≠ q := D.edgePair.apply_ne q
  have hpeq : D.edgePair.val p ≠ q := hqe.symm
  have hqep : D.edgePair.val q ≠ p := fun h ↦ hqe (by rw [← h, D.edgePair.apply_apply])
  have hpeqe : D.edgePair.val p ≠ D.edgePair.val q := D.edgePair.val.injective.ne hqp.symm
  have hd1 : D₁.detachedCircleCount c₁ false = 0 := by
    apply D₁.detachedCircleCount_eq_zero c₁ false
    intro k l; fin_cases k <;> fin_cases l <;> simp [D₁, c₁]
  have hd2 : D₂.detachedCircleCount c₂ false = 0 := by
    apply D₂.detachedCircleCount_eq_zero c₂ false
    intro k l; fin_cases k <;> fin_cases l <;> simp [D₂, c₂]
  have hB1_old := insertClasp_resolveB_old_true D p q hqp hqe
  have hB2_old : ∀ (i : Fin n) (k : Fin 4),
      (D₂.resolveCrossing c₂ false).edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
        if D.crossing i k = p then crossingSlotEquiv (n + 1) (d, 0)
        else if D.crossing i k = q then crossingSlotEquiv (n + 1) (d, 1)
        else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (d, 3)
        else if D.crossing i k = D.edgePair.val q then crossingSlotEquiv (n + 1) (d, 2)
        else liftPos D (D.edgePair.val (D.crossing i k)) := by
    intro i k
    by_cases hp : D.crossing i k = p
    · simp only [hp, ↓reduceIte]
      refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ false ?_
      rw [succAbove_last_castSucc, succAbove_last_last, insertClasp_crossing_old, hp,
        insertClasp_crossing_first]; simp [D₂]
    · simp only [hp, ↓reduceIte]; by_cases hq : D.crossing i k = q
      · simp only [hq, ↓reduceIte]
        refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ false ?_
        rw [succAbove_last_castSucc, succAbove_last_last, insertClasp_crossing_old, hq,
          insertClasp_crossing_first]; simp [D₂]
      · simp only [hq, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
        · simp only [hdp, ↓reduceIte]
          refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₂ false (m := 3) ?_ ?_
          · rw [succAbove_last_castSucc, insertClasp_crossing_old, hdp,
              insertClasp_crossing_second]; simp [D₂]
          · rw [succAbove_last_last, insertClasp_crossing_first]
            simp [D₂, c₂, Equiv.swap_apply_def]
        · simp only [hdp, ↓reduceIte]; by_cases hdq : D.crossing i k = D.edgePair.val q
          · simp only [hdq, ↓reduceIte]
            refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₂ false
              (m := 2) ?_ ?_
            · rw [succAbove_last_castSucc, insertClasp_crossing_old, hdq,
                insertClasp_crossing_second]; simp [D₂]
            · rw [succAbove_last_last, insertClasp_crossing_first]
              simp [D₂, c₂, Equiv.swap_apply_def]
          · simp only [hdq, ↓reduceIte]
            refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ false ?_
            rw [succAbove_last_castSucc, succAbove_last_castSucc,
              insertClasp_crossing_old, insertClasp_crossing_old, crossing_pos]
            exact D.insertClasp_edgePair_inl_inl_of_ne p q false hqp hqe hp hdp hq hdq
  apply PDCode.ext
  · simp
  · apply Subtype.ext; apply Equiv.ext; intro x
    obtain ⟨⟨j, k⟩, rfl⟩ := (crossingSlotEquiv (n + 1)).surjective x
    induction j using Fin.lastCases with
    | cast i => rw [hB2_old, hB1_old]
    | last =>
      have hsym (E : PDCode (n + 1)) (hE : ∀ (i : Fin n) (k : Fin 4),
          E.edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
            if D.crossing i k = p then crossingSlotEquiv (n + 1) (d, 0)
            else if D.crossing i k = q then crossingSlotEquiv (n + 1) (d, 1)
            else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (d, 3)
            else if D.crossing i k = D.edgePair.val q then crossingSlotEquiv (n + 1) (d, 2)
            else liftPos D (D.edgePair.val (D.crossing i k))) :
          E.edgePair.val (crossingSlotEquiv (n + 1) (d, k)) =
            ![liftPos D p, liftPos D q, liftPos D (D.edgePair.val q),
              liftPos D (D.edgePair.val p)] k := by
        fin_cases k
        · exact E.edgePair.apply_eq_of_apply_eq
            (by simpa [crossing_pos, d, d] using hE (pos D p).1 (pos D p).2)
        · exact E.edgePair.apply_eq_of_apply_eq
            (by simpa [crossing_pos, d, hqp] using hE (pos D q).1 (pos D q).2)
        · exact E.edgePair.apply_eq_of_apply_eq
            (by simpa [crossing_pos, d, hqep, hqe', hpeqe.symm] using
              hE (pos D (D.edgePair.val q)).1 (pos D (D.edgePair.val q)).2)
        · exact E.edgePair.apply_eq_of_apply_eq
            (by simpa [crossing_pos, d, hpe, hpeq] using
              hE (pos D (D.edgePair.val p)).1 (pos D (D.edgePair.val p)).2)
      rw [hsym _ hB2_old, hsym _ hB1_old]
  · rw [resolveCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount]
    simp [D₁, D₂, c₁, c₂, hd1, hd2]
  · funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp

private theorem insertClasp_resolve_data {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    let D' := D.insertClasp p q b hqp hqe
    let c : Fin (n + 2) := if b then (Fin.last n).castSucc else Fin.last (n + 1)
    let d : Fin (n + 1) := Fin.last n
    D'.detachedCircleCount c true = 0 ∧
    (D'.resolveCrossing c true).detachedCircleCount d true = 0 ∧
    (D'.resolveCrossing c true).resolveCrossing d false =
      ((D'.resolveCrossing c true).resolveCrossing d true).adjoinCircle ∧
    (D'.resolveCrossing c false).resolveCrossing d false =
      (D'.resolveCrossing c true).resolveCrossing d true ∧
    (D'.resolveCrossing c false).resolveCrossing d true =
      D.relabel D.halfEdge.symm (Equiv.refl _) := by
  intro D' c d
  have hpe : D.edgePair.val p ≠ p := D.edgePair.apply_ne p
  have hqe' : D.edgePair.val q ≠ q := D.edgePair.apply_ne q
  have hpeq : D.edgePair.val p ≠ q := hqe.symm
  have hqep : D.edgePair.val q ≠ p := fun h ↦ hqe (by rw [← h, D.edgePair.apply_apply])
  have hpeqe : D.edgePair.val p ≠ D.edgePair.val q := D.edgePair.val.injective.ne hqp.symm
  let D₁ := D.insertClasp p q true hqp hqe
  let c₁ : Fin (n + 2) := (Fin.last n).castSucc
  have hdB1 : D₁.detachedCircleCount c₁ false = 0 := by
    apply D₁.detachedCircleCount_eq_zero c₁ false
    intro k l; fin_cases k <;> fin_cases l <;> simp [D₁, c₁]
  have hB1_old := insertClasp_resolveB_old_true D p q hqp hqe
  have hB1_d : ∀ k : Fin 4,
      (D₁.resolveCrossing c₁ false).edgePair.val (crossingSlotEquiv (n + 1) (d, k)) =
        ![liftPos D p, liftPos D q, liftPos D (D.edgePair.val q),
          liftPos D (D.edgePair.val p)] k := by
    intro k; fin_cases k
    · exact (D₁.resolveCrossing c₁ false).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, d] using hB1_old (pos D p).1 (pos D p).2)
    · exact (D₁.resolveCrossing c₁ false).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, hqp] using hB1_old (pos D q).1 (pos D q).2)
    · exact (D₁.resolveCrossing c₁ false).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, hqep, hqe', hpeqe.symm] using
          hB1_old (pos D (D.edgePair.val q)).1 (pos D (D.edgePair.val q)).2)
    · exact (D₁.resolveCrossing c₁ false).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, hpe, hpeq] using
          hB1_old (pos D (D.edgePair.val p)).1 (pos D (D.edgePair.val p)).2)
  have hd_overB1 : (D₁.resolveCrossing c₁ false).overPair d = false := by
    simp [D₁, c₁, d]
  have hdB1_det : ∀ t : Bool, (D₁.resolveCrossing c₁ false).detachedCircleCount d t = 0 := by
    intro t
    apply (D₁.resolveCrossing c₁ false).detachedCircleCount_eq_zero d t
    intro k l
    rw [crossing_resolveCrossing, crossing_resolveCrossing, hB1_d]
    fin_cases k <;> intro h <;>
      exact Fin.castSucc_ne_last _ (congrArg Prod.fst ((crossingSlotEquiv (n + 1)).injective h))
  have hB1_true : (D₁.resolveCrossing c₁ false).resolveCrossing d true =
      D.relabel D.halfEdge.symm (Equiv.refl _) := by
    apply PDCode.ext
    · rw [resolveCrossing_halfEdge]; exact D.relabel_halfEdge_symm_halfEdge.symm
    · apply Subtype.ext; apply Equiv.ext; intro x
      obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [relabel_halfEdge_symm_edgePair, ← crossingSlot_pos]
      by_cases hp : D.crossing i k = p
      · rw [hp]
        refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
          (D₁.resolveCrossing c₁ false)
          d true (m := 0) ?_ ?_
        · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
            hB1_old]; simp only [hp, ↓reduceIte]; rfl
        · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
            hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d 3
      · by_cases hq : D.crossing i k = q
        · rw [hq]
          refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (D₁.resolveCrossing c₁ false)
            d true (m := 1) ?_ ?_
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hB1_old]; rw [ite_of_false hp, ite_of_true hq]
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d 2
        · by_cases hdp : D.crossing i k = D.edgePair.val p
          · rw [hdp, D.edgePair.apply_apply]
            refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
              (D₁.resolveCrossing c₁ false)
              d true (m := 3) ?_ ?_
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hB1_old]; rw [ite_of_false hp, ite_of_false hq, ite_of_true hdp]
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d 0
          · by_cases hdq : D.crossing i k = D.edgePair.val q
            · rw [hdq, D.edgePair.apply_apply]
              refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
                (D₁.resolveCrossing c₁ false)
                d true (m := 2) ?_ ?_
              · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                  hB1_old]; rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_true hdq]
              · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                  hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d 1
            · refine (D₁.resolveCrossing c₁ false).resolveCrossing_edgePair_val_of_edgePair_val_eq
                d true ?_
              rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
                crossing_resolveCrossing, crossing_resolveCrossing, hB1_old]
              rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_false hdq]; rfl
    · simp [resolveCrossing_crossinglessComponentCount, hdB1, hdB1_det, D₁]
    · funext i
      simp [D₁, c₁, d, succAbove_last_eq_castSucc]
  have hB1_false_edge : ∀ (i : Fin n) (k : Fin 4),
      ((D₁.resolveCrossing c₁ false).resolveCrossing d false).edgePair.val
          (crossingSlotEquiv n (i, k)) =
        if D.crossing i k = p then D.halfEdge.symm q
        else if D.crossing i k = q then D.halfEdge.symm p
        else if D.crossing i k = D.edgePair.val p then D.halfEdge.symm (D.edgePair.val q)
        else if D.crossing i k = D.edgePair.val q then D.halfEdge.symm (D.edgePair.val p)
        else D.halfEdge.symm (D.edgePair.val (D.crossing i k)) := by
    intro i k
    by_cases hp : D.crossing i k = p
    · simp only [hp, ↓reduceIte, ← crossingSlot_pos]
      refine (D₁.resolveCrossing c₁ false).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
        d false (m := 0) ?_ ?_
      · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
          hB1_old]; simp only [hp, ↓reduceIte]; rfl
      · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
          hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d 1
    · simp only [hp, ↓reduceIte]; by_cases hq : D.crossing i k = q
      · simp only [hq, ↓reduceIte, ← crossingSlot_pos]
        refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
          (D₁.resolveCrossing c₁ false)
          d false (m := 1) ?_ ?_
        · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
            hB1_old]; rw [ite_of_false hp, ite_of_true hq]
        · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
            hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d 0
      · simp only [hq, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
        · simp only [hdp, ↓reduceIte, ← crossingSlot_pos]
          refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (D₁.resolveCrossing c₁ false)
            d false (m := 3) ?_ ?_
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hB1_old]; rw [ite_of_false hp, ite_of_false hq, ite_of_true hdp]
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d 2
        · simp only [hdp, ↓reduceIte]; by_cases hdq : D.crossing i k = D.edgePair.val q
          · simp only [hdq, ↓reduceIte, ← crossingSlot_pos]
            refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
              (D₁.resolveCrossing c₁ false)
              d false (m := 2) ?_ ?_
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hB1_old]; rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_true hdq]
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d 3
          · simp only [hdq, ↓reduceIte, ← crossingSlot_pos]
            refine (D₁.resolveCrossing c₁ false).resolveCrossing_edgePair_val_of_edgePair_val_eq
              d false ?_
            rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
              crossing_resolveCrossing, crossing_resolveCrossing, hB1_old]
            rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_false hdq]; rfl
  have hB_eq : D'.resolveCrossing c false = D₁.resolveCrossing c₁ false := by
    cases b
    · exact insertClasp_resolveB_eq D p q hqp hqe
    · rfl
  cases b with
  | true =>
    simp only [D', c, ↓reduceIte] at hB_eq ⊢
    have hdA : D₁.detachedCircleCount c₁ true = 0 := by
      apply D₁.detachedCircleCount_eq_zero c₁ true
      intro k l; fin_cases k <;> fin_cases l <;> simp [D₁, c₁]
    have hDA_old : ∀ (i : Fin n) (k : Fin 4),
        (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
          if D.crossing i k = p then liftPos D q
          else if D.crossing i k = q then liftPos D p
          else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (d, 3)
          else if D.crossing i k = D.edgePair.val q then crossingSlotEquiv (n + 1) (d, 2)
          else liftPos D (D.edgePair.val (D.crossing i k)) := by
      intro i k
      by_cases hp : D.crossing i k = p
      · simp only [hp, ↓reduceIte]
        refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ true (m := 0) ?_ ?_
        · rw [succAbove_castSucc_last_castSucc, insertClasp_crossing_old, hp,
            insertClasp_crossing_first]; simp [D₁]
        · rw [succAbove_castSucc_last_castSucc, insertClasp_crossing_old, crossing_pos]
          simp [D₁, c₁, Equiv.swap_apply_def]
      · simp only [hp, ↓reduceIte]; by_cases hq : D.crossing i k = q
        · simp only [hq, ↓reduceIte]
          refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ true (m := 1) ?_ ?_
          · rw [succAbove_castSucc_last_castSucc, insertClasp_crossing_old, hq,
              insertClasp_crossing_first]; simp [D₁]
          · rw [succAbove_castSucc_last_castSucc, insertClasp_crossing_old, crossing_pos]
            simp [D₁, c₁, Equiv.swap_apply_def]
        · simp only [hq, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
          · simp only [hdp, ↓reduceIte]
            refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ true ?_
            rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_last,
              insertClasp_crossing_old, hdp, insertClasp_crossing_second]; simp [D₁]
          · simp only [hdp, ↓reduceIte]; by_cases hdq : D.crossing i k = D.edgePair.val q
            · simp only [hdq, ↓reduceIte]
              refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ true ?_
              rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_last,
                insertClasp_crossing_old, hdq, insertClasp_crossing_second]; simp [D₁]
            · simp only [hdq, ↓reduceIte]
              refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ true ?_
              rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_castSucc,
                insertClasp_crossing_old, insertClasp_crossing_old, crossing_pos]
              exact D.insertClasp_edgePair_inl_inl_of_ne p q true hqp hqe hp hdp hq hdq
    have hDA_d0 : (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 0)) =
        crossingSlotEquiv (n + 1) (d, 1) := by
      refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ true (m := 3) ?_ ?_
      · rw [succAbove_castSucc_last_last, insertClasp_crossing_second,
          insertClasp_crossing_first]; simp [D₁]
      · rw [succAbove_castSucc_last_last, insertClasp_crossing_second]
        simp [D₁, c₁, Equiv.swap_apply_def]
    have hDA_d1 : (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 1)) =
        crossingSlotEquiv (n + 1) (d, 0) :=
      (D₁.resolveCrossing c₁ true).edgePair.apply_eq_of_apply_eq hDA_d0
    have hDA_d2 : (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 2)) =
        liftPos D (D.edgePair.val q) :=
      (D₁.resolveCrossing c₁ true).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, hqep, hqe', hpeqe.symm] using
          hDA_old (pos D (D.edgePair.val q)).1 (pos D (D.edgePair.val q)).2)
    have hDA_d3 : (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 3)) =
        liftPos D (D.edgePair.val p) :=
      (D₁.resolveCrossing c₁ true).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, hpe, hpeq] using
          hDA_old (pos D (D.edgePair.val p)).1 (pos D (D.edgePair.val p)).2)
    have hd_overA : (D₁.resolveCrossing c₁ true).overPair d = false := by
      simp [D₁, c₁, d]
    have hd00 : (D₁.resolveCrossing c₁ true).detachedCircleCount d true = 0 := by
      rw [detachedCircleCount_overFalse_true _ d hd_overA]
      simp only [crossing_resolveCrossing, hDA_d0, hDA_d2, hDA_d3]
      simp [d]
    have hd01 : (D₁.resolveCrossing c₁ true).detachedCircleCount d false = 1 := by
      rw [detachedCircleCount_overFalse_false _ d hd_overA]
      simp only [crossing_resolveCrossing, hDA_d0, hDA_d2]
      simp [d]
    have hDA_edge (t : Bool) (i : Fin n) (k : Fin 4) :
        ((D₁.resolveCrossing c₁ true).resolveCrossing d t).edgePair.val
            (crossingSlotEquiv n (i, k)) =
          ((D₁.resolveCrossing c₁ false).resolveCrossing d false).edgePair.val
            (crossingSlotEquiv n (i, k)) := by
      rw [hB1_false_edge]
      by_cases hp : D.crossing i k = p
      · simp only [hp, ↓reduceIte, ← crossingSlot_pos]
        refine (D₁.resolveCrossing c₁ true).resolveCrossing_edgePair_val_of_edgePair_val_eq d t ?_
        rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
          crossing_resolveCrossing, crossing_resolveCrossing, hDA_old]
        simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]; by_cases hq : D.crossing i k = q
        · simp only [hq, ↓reduceIte, ← crossingSlot_pos]
          refine (D₁.resolveCrossing c₁ true).resolveCrossing_edgePair_val_of_edgePair_val_eq d t ?_
          rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
            crossing_resolveCrossing, crossing_resolveCrossing, hDA_old]
          rw [ite_of_false hp, ite_of_true hq]; rfl
        · simp only [hq, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
          · simp only [hdp, ↓reduceIte, ← crossingSlot_pos]
            cases t
            · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
                (D₁.resolveCrossing c₁ true)
                d false (m := 3) ?_ ?_
              · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                  hDA_old]; rw [ite_of_false hp, ite_of_false hq, ite_of_true hdp]
              · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                  hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d2
            · refine resolveCrossing_edgePair_selfLoop (D₁.resolveCrossing c₁ true) d true
                (m₁ := 3) (m₂ := 1) ?_ ?_ ?_
              · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                  hDA_old]; rw [ite_of_false hp, ite_of_false hq, ite_of_true hdp]
              · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overA]
                simpa [Equiv.swap_apply_def] using hDA_d0
              · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                  hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d2
          · simp only [hdp, ↓reduceIte]; by_cases hdq : D.crossing i k = D.edgePair.val q
            · simp only [hdq, ↓reduceIte, ← crossingSlot_pos]
              cases t
              · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
                  (D₁.resolveCrossing c₁ true)
                  d false (m := 2) ?_ ?_
                · rw [succAbove_last_eq_castSucc,
                  crossing_resolveCrossing, crossing_resolveCrossing,
                    hDA_old]
                  rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_true hdq]
                · rw [succAbove_last_eq_castSucc,
                  crossing_resolveCrossing, crossing_resolveCrossing,
                    hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d3
              · refine resolveCrossing_edgePair_selfLoop (D₁.resolveCrossing c₁ true) d true
                  (m₁ := 2) (m₂ := 0) ?_ ?_ ?_
                · rw [succAbove_last_eq_castSucc,
                  crossing_resolveCrossing, crossing_resolveCrossing,
                    hDA_old]
                  rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_true hdq]
                · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overA]
                  simpa [Equiv.swap_apply_def] using hDA_d1
                · rw [succAbove_last_eq_castSucc,
                  crossing_resolveCrossing, crossing_resolveCrossing,
                    hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d3
            · simp only [hdq, ↓reduceIte, ← crossingSlot_pos]
              refine (D₁.resolveCrossing c₁ true).resolveCrossing_edgePair_val_of_edgePair_val_eq
                d t ?_
              rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
                crossing_resolveCrossing, crossing_resolveCrossing, hDA_old]
              rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_false hdq]; rfl
    refine ⟨hdA, hd00, ?_, ?_, hB1_true⟩
    · apply PDCode.ext
      · simp
      · apply Subtype.ext; apply Equiv.ext; intro x
        obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
        change ((D₁.resolveCrossing c₁ true).resolveCrossing d false).edgePair.val _ =
          ((D₁.resolveCrossing c₁ true).resolveCrossing d true).adjoinCircle.edgePair.val _
        rw [adjoinCircle_edgePair, hDA_edge false, ← hDA_edge true]
      · change ((D₁.resolveCrossing c₁ true).resolveCrossing d false).crossinglessComponentCount =
          PDCode.crossinglessComponentCount
            ((D₁.resolveCrossing c₁ true).resolveCrossing d true).adjoinCircle
        simp [resolveCrossing_crossinglessComponentCount, hd00, hd01]
      · funext i; simp
    · apply PDCode.ext
      · simp
      · apply Subtype.ext; apply Equiv.ext; intro x
        obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
        exact (hDA_edge true i k).symm
      · change ((D₁.resolveCrossing c₁ false).resolveCrossing d false).crossinglessComponentCount =
          ((D₁.resolveCrossing c₁ true).resolveCrossing d true).crossinglessComponentCount
        simp [resolveCrossing_crossinglessComponentCount, hdA, hd00, hdB1, hdB1_det]
      · funext i
        simp
  | false =>
    simp only [D', c] at hB_eq ⊢
    let D₂ := D.insertClasp p q false hqp hqe
    let c₂ : Fin (n + 2) := Fin.last (n + 1)
    have hdA : D₂.detachedCircleCount c₂ true = 0 := by
      apply D₂.detachedCircleCount_eq_zero c₂ true
      intro k l; fin_cases k <;> fin_cases l <;> simp [D₂, c₂]
    have hDA_old : ∀ (i : Fin n) (k : Fin 4),
        (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
          if D.crossing i k = p then crossingSlotEquiv (n + 1) (d, 0)
          else if D.crossing i k = q then crossingSlotEquiv (n + 1) (d, 1)
          else if D.crossing i k = D.edgePair.val p then liftPos D (D.edgePair.val q)
          else if D.crossing i k = D.edgePair.val q then liftPos D (D.edgePair.val p)
          else liftPos D (D.edgePair.val (D.crossing i k)) := by
      intro i k
      by_cases hp : D.crossing i k = p
      · simp only [hp, ↓reduceIte]
        refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ true ?_
        rw [succAbove_last_castSucc, succAbove_last_last,
          insertClasp_crossing_old, hp, insertClasp_crossing_first]; simp [D₂]
      · simp only [hp, ↓reduceIte]; by_cases hq : D.crossing i k = q
        · simp only [hq, ↓reduceIte]
          refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ true ?_
          rw [succAbove_last_castSucc, succAbove_last_last,
            insertClasp_crossing_old, hq, insertClasp_crossing_first]; simp [D₂]
        · simp only [hq, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
          · simp only [hdp, ↓reduceIte]
            refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
              D₂ c₂ true (m := 3) ?_ ?_
            · rw [succAbove_last_castSucc, insertClasp_crossing_old, hdp,
                insertClasp_crossing_second]; simp [D₂]
            · rw [succAbove_last_castSucc, insertClasp_crossing_old, crossing_pos]
              simp [D₂, c₂, Equiv.swap_apply_def]
          · simp only [hdp, ↓reduceIte]; by_cases hdq : D.crossing i k = D.edgePair.val q
            · simp only [hdq, ↓reduceIte]
              refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₂ true
                (m := 2) ?_ ?_
              · rw [succAbove_last_castSucc, insertClasp_crossing_old, hdq,
                  insertClasp_crossing_second]; simp [D₂]
              · rw [succAbove_last_castSucc, insertClasp_crossing_old, crossing_pos]
                simp [D₂, c₂, Equiv.swap_apply_def]
            · simp only [hdq, ↓reduceIte]
              refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ true ?_
              rw [succAbove_last_castSucc, succAbove_last_castSucc,
                insertClasp_crossing_old, insertClasp_crossing_old, crossing_pos]
              exact D.insertClasp_edgePair_inl_inl_of_ne p q false hqp hqe hp hdp hq hdq
    have hDA_d0 : (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 0)) =
        liftPos D p :=
      (D₂.resolveCrossing c₂ true).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, d] using hDA_old (pos D p).1 (pos D p).2)
    have hDA_d1 : (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 1)) =
        liftPos D q :=
      (D₂.resolveCrossing c₂ true).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, hqp] using hDA_old (pos D q).1 (pos D q).2)
    have hDA_d2 : (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 2)) =
        crossingSlotEquiv (n + 1) (d, 3) := by
      refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₂ true (m := 1) ?_ ?_
      · rw [succAbove_last_last, insertClasp_crossing_first, insertClasp_crossing_second]
        simp [D₂]
      · rw [succAbove_last_last, insertClasp_crossing_first]
        simp [D₂, c₂, Equiv.swap_apply_def]
    have hDA_d3 : (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 3)) =
        crossingSlotEquiv (n + 1) (d, 2) :=
      (D₂.resolveCrossing c₂ true).edgePair.apply_eq_of_apply_eq hDA_d2
    have hd_overA : (D₂.resolveCrossing c₂ true).overPair d = false := by
      simp [D₂, c₂, d, succAbove_last_last]
    have hd00 : (D₂.resolveCrossing c₂ true).detachedCircleCount d true = 0 := by
      rw [detachedCircleCount_overFalse_true _ d hd_overA]
      simp only [crossing_resolveCrossing, hDA_d0, hDA_d2]
      simp [d]
    have hd01 : (D₂.resolveCrossing c₂ true).detachedCircleCount d false = 1 := by
      rw [detachedCircleCount_overFalse_false _ d hd_overA]
      simp only [crossing_resolveCrossing, hDA_d0, hDA_d1, hDA_d2]
      simp [d]
    have hDA_edge (t : Bool) (i : Fin n) (k : Fin 4) :
        ((D₂.resolveCrossing c₂ true).resolveCrossing d t).edgePair.val
            (crossingSlotEquiv n (i, k)) =
          ((D₁.resolveCrossing c₁ false).resolveCrossing d false).edgePair.val
            (crossingSlotEquiv n (i, k)) := by
      rw [hB1_false_edge]
      by_cases hp : D.crossing i k = p
      · simp only [hp, ↓reduceIte, ← crossingSlot_pos]
        cases t
        · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (D₂.resolveCrossing c₂ true)
            d false (m := 0) ?_ ?_
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hDA_old]; simp only [hp, ↓reduceIte]
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d1
        · refine resolveCrossing_edgePair_selfLoop (D₂.resolveCrossing c₂ true) d true
            (m₁ := 0) (m₂ := 2) ?_ ?_ ?_
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hDA_old]; simp only [hp, ↓reduceIte]
          · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overA]
            simpa [Equiv.swap_apply_def] using hDA_d3
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d1
      · simp only [hp, ↓reduceIte]; by_cases hq : D.crossing i k = q
        · simp only [hq, ↓reduceIte, ← crossingSlot_pos]
          cases t
          · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
              (D₂.resolveCrossing c₂ true)
              d false (m := 1) ?_ ?_
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hDA_old]; rw [ite_of_false hp, ite_of_true hq]
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d0
          · refine resolveCrossing_edgePair_selfLoop (D₂.resolveCrossing c₂ true) d true
              (m₁ := 1) (m₂ := 3) ?_ ?_ ?_
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hDA_old]; rw [ite_of_false hp, ite_of_true hq]
            · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overA]
              simpa [Equiv.swap_apply_def] using hDA_d2
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d0
        · simp only [hq, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
          · simp only [hdp, ↓reduceIte, ← crossingSlot_pos]
            refine (D₂.resolveCrossing c₂ true).resolveCrossing_edgePair_val_of_edgePair_val_eq
              d t ?_
            rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
              crossing_resolveCrossing, crossing_resolveCrossing, hDA_old]
            rw [ite_of_false hp, ite_of_false hq, ite_of_true hdp]; rfl
          · simp only [hdp, ↓reduceIte]; by_cases hdq : D.crossing i k = D.edgePair.val q
            · simp only [hdq, ↓reduceIte, ← crossingSlot_pos]
              refine (D₂.resolveCrossing c₂ true).resolveCrossing_edgePair_val_of_edgePair_val_eq
                d t ?_
              rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
                crossing_resolveCrossing, crossing_resolveCrossing, hDA_old]
              rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_true hdq]; rfl
            · simp only [hdq, ↓reduceIte, ← crossingSlot_pos]
              refine (D₂.resolveCrossing c₂ true).resolveCrossing_edgePair_val_of_edgePair_val_eq
                d t ?_
              rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
                crossing_resolveCrossing, crossing_resolveCrossing, hDA_old]
              rw [ite_of_false hp, ite_of_false hq, ite_of_false hdp, ite_of_false hdq]; rfl
    refine ⟨hdA, hd00, ?_, ?_, by rw [hB_eq]; exact hB1_true⟩
    · apply PDCode.ext
      · simp
      · apply Subtype.ext; apply Equiv.ext; intro x
        obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
        change ((D₂.resolveCrossing c₂ true).resolveCrossing d false).edgePair.val _ =
          ((D₂.resolveCrossing c₂ true).resolveCrossing d true).adjoinCircle.edgePair.val _
        rw [adjoinCircle_edgePair, hDA_edge false, ← hDA_edge true]
      · change ((D₂.resolveCrossing c₂ true).resolveCrossing d false).crossinglessComponentCount =
          PDCode.crossinglessComponentCount
            ((D₂.resolveCrossing c₂ true).resolveCrossing d true).adjoinCircle
        simp [resolveCrossing_crossinglessComponentCount, hd00, hd01]
      · funext i; simp
    · rw [hB_eq]
      apply PDCode.ext
      · simp
      · apply Subtype.ext; apply Equiv.ext; intro x
        obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
        exact (hDA_edge true i k).symm
      · change ((D₁.resolveCrossing c₁ false).resolveCrossing d false).crossinglessComponentCount =
          ((D₂.resolveCrossing c₂ true).resolveCrossing d true).crossinglessComponentCount
        simp [resolveCrossing_crossinglessComponentCount, hdA, hd00, hdB1, hdB1_det, D₁, D₂]
      · funext i
        simp [D₁, c₁, d]

/-- **Reidemeister II invariance (arc-arc clasp)** on the Khovanov bracket:
`⟦D.insertClasp p q b⟧ʲ⟦1⟧ ≅ ⟦D⟧ʲ⁻¹` in the homotopy category. -/
def insertClaspBracketHomotopyIso {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (hD : D.IsPlanar) (hD' : (D.insertClasp p q b hqp hqe).IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (((D.insertClasp p q b hqp hqe).khovanovBracket hD' R j)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D.khovanovBracket hD R (j - 1)) := by
  have ⟨hdA, hd00, h01, h11, h10⟩ := insertClasp_resolve_data D p q b hqp hqe
  let c : Fin (n + 2) := if b then (Fin.last n).castSucc else Fin.last (n + 1)
  let d : Fin (n + 1) := Fin.last n
  exact bracketHomotopyIsoOfClaspEq c d h01 h11
    ((ResolutionEquiv.relabel D D.halfEdge.symm (Equiv.refl _)).trans
      (ResolutionEquiv.ofEq h10.symm))
    (by simp) hdA hd00 hD' hD R j

end InsertClasp


end PaperLib.KhovanovReidemeister
