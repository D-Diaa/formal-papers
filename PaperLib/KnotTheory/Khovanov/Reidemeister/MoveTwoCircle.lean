/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.TwoCrossingSquare
public import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Basic
public import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Circles

/-!
# Reidemeister II Invariance of the Khovanov Bracket (Circle-Arc and Two-Circle Clasps)

This module proves invariance of the Khovanov bracket in the homotopy category under the two
circle-involving forms of the second Reidemeister move:
- `insertCircleClaspBracketHomotopyIso`: pushing a crossing-free circle across an arc
  (`PDCode.insertCircleClasp`);
- `adjoinTwoCircleClaspBracketHomotopyIso`: adjoining a two-crossing clasp on two crossing-free
  circles (`PDCode.adjoinTwoCircleClasp`).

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

open CategoryTheory CategoryTheory.Limits Finset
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

/-! ### 2. Clasp insertion between an arc and a crossing-free circle (`PDCode.insertCircleClasp`) -/

section InsertCircleClasp

private theorem insertCircleClasp_crossing_old {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool)
    (i : Fin n) (k : Fin 4) :
    (D.insertCircleClasp p b).crossing i.castSucc.castSucc k =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (D.crossing i k)))) := by
  simp [crossing_apply, crossingSlotEquiv_succ_castSucc]

private theorem insertCircleClasp_crossing_first {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool)
    (k : Fin 4) :
    (D.insertCircleClasp p b).crossing (Fin.last n).castSucc k =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr k))) := by
  simp [crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last]

private theorem insertCircleClasp_crossing_second {n : ℕ} (D : PDCode n) (p : Fin (4 * n))
    (b : Bool) (k : Fin 4) :
    (D.insertCircleClasp p b).crossing (Fin.last (n + 1)) k =
      halfEdgeSuccEquiv (n + 1) (.inr k) := by
  simp [crossing_apply, crossingSlotEquiv_succ_last]

private theorem insertCircleClasp_resolveB_old_true {n : ℕ} (D : PDCode n) (p : Fin (4 * n))
    (i : Fin n) (k : Fin 4) :
    ((D.insertCircleClasp p true).resolveCrossing (Fin.last n).castSucc false).edgePair.val
        (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
      if D.crossing i k = p then crossingSlotEquiv (n + 1) (Fin.last n, 0)
      else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (Fin.last n, 3)
      else liftPos D (D.edgePair.val (D.crossing i k)) := by
  let D₁ := D.insertCircleClasp p true
  let c₁ : Fin (n + 2) := (Fin.last n).castSucc
  by_cases hp : D.crossing i k = p
  · simp only [hp, ↓reduceIte]
    refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ false (m := 0) ?_ ?_
    · rw [succAbove_castSucc_last_castSucc, insertCircleClasp_crossing_old, hp,
        insertCircleClasp_crossing_first]; simp [D₁]
    · rw [succAbove_castSucc_last_last, insertCircleClasp_crossing_second]
      simp [D₁, c₁, Equiv.swap_apply_def]
  · simp only [hp, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
    · simp only [hdp, ↓reduceIte]
      refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ false ?_
      rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_last,
        insertCircleClasp_crossing_old, hdp, insertCircleClasp_crossing_second]; simp [D₁]
    · simp only [hdp, ↓reduceIte]
      refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ false ?_
      rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_castSucc,
        insertCircleClasp_crossing_old, insertCircleClasp_crossing_old, crossing_pos]
      exact D.insertCircleClasp_edgePair_old p true hp hdp

private theorem insertCircleClasp_resolveB_d1_true {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) :
    ((D.insertCircleClasp p true).resolveCrossing (Fin.last n).castSucc false).edgePair.val
        (crossingSlotEquiv (n + 1) (Fin.last n, 1)) =
      crossingSlotEquiv (n + 1) (Fin.last n, 2) := by
  let D₁ := D.insertCircleClasp p true
  let c₁ : Fin (n + 2) := (Fin.last n).castSucc
  refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ false (m := 2) ?_ ?_
  · rw [succAbove_castSucc_last_last, insertCircleClasp_crossing_second,
      insertCircleClasp_crossing_first]; simp [D₁]
  · rw [succAbove_castSucc_last_last, insertCircleClasp_crossing_second]
    simp [D₁, c₁, Equiv.swap_apply_def]

private theorem insertCircleClasp_resolveB_eq {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) :
    (D.insertCircleClasp p false).resolveCrossing (Fin.last (n + 1)) false =
      (D.insertCircleClasp p true).resolveCrossing (Fin.last n).castSucc false := by
  let D₁ := D.insertCircleClasp p true
  let D₂ := D.insertCircleClasp p false
  let c₁ : Fin (n + 2) := (Fin.last n).castSucc
  let c₂ : Fin (n + 2) := Fin.last (n + 1)
  let d : Fin (n + 1) := Fin.last n
  have hpe : D.edgePair.val p ≠ p := D.edgePair.apply_ne p
  have hd1 : D₁.detachedCircleCount c₁ false = 0 := by
    apply D₁.detachedCircleCount_eq_zero c₁ false
    intro k l; fin_cases k <;> fin_cases l <;> simp [D₁, c₁]
  have hd2 : D₂.detachedCircleCount c₂ false = 0 := by
    apply D₂.detachedCircleCount_eq_zero c₂ false
    intro k l; fin_cases k <;> fin_cases l <;> simp [D₂, c₂]
  have hB1_old := insertCircleClasp_resolveB_old_true D p
  have hB1_d1 := insertCircleClasp_resolveB_d1_true D p
  have hB2_old : ∀ (i : Fin n) (k : Fin 4),
      (D₂.resolveCrossing c₂ false).edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
        if D.crossing i k = p then crossingSlotEquiv (n + 1) (d, 0)
        else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (d, 3)
        else liftPos D (D.edgePair.val (D.crossing i k)) := by
    intro i k
    by_cases hp : D.crossing i k = p
    · simp only [hp, ↓reduceIte]
      refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ false ?_
      rw [succAbove_last_castSucc, succAbove_last_last, insertCircleClasp_crossing_old, hp,
        insertCircleClasp_crossing_first]; simp [D₂]
    · simp only [hp, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
      · simp only [hdp, ↓reduceIte]
        refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₂ false (m := 3) ?_ ?_
        · rw [succAbove_last_castSucc, insertCircleClasp_crossing_old, hdp,
            insertCircleClasp_crossing_second]; simp [D₂]
        · rw [succAbove_last_last, insertCircleClasp_crossing_first]
          simp [D₂, c₂, Equiv.swap_apply_def]
      · simp only [hdp, ↓reduceIte]
        refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ false ?_
        rw [succAbove_last_castSucc, succAbove_last_castSucc,
          insertCircleClasp_crossing_old, insertCircleClasp_crossing_old, crossing_pos]
        exact D.insertCircleClasp_edgePair_old p false hp hdp
  have hB2_d1 : (D₂.resolveCrossing c₂ false).edgePair.val (crossingSlotEquiv (n + 1) (d, 1)) =
      crossingSlotEquiv (n + 1) (d, 2) := by
    refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₂ false (m := 2) ?_ ?_
    · rw [succAbove_last_last, insertCircleClasp_crossing_first,
        insertCircleClasp_crossing_second]; simp [D₂]
    · rw [succAbove_last_last, insertCircleClasp_crossing_first]
      simp [D₂, c₂, Equiv.swap_apply_def]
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
            else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (d, 3)
            else liftPos D (D.edgePair.val (D.crossing i k)))
          (hd12 : E.edgePair.val (crossingSlotEquiv (n + 1) (d, 1)) =
            crossingSlotEquiv (n + 1) (d, 2)) :
          E.edgePair.val (crossingSlotEquiv (n + 1) (d, k)) =
            ![liftPos D p, crossingSlotEquiv (n + 1) (d, 2), crossingSlotEquiv (n + 1) (d, 1),
              liftPos D (D.edgePair.val p)] k := by
        fin_cases k
        · exact E.edgePair.apply_eq_of_apply_eq
            (by simpa [crossing_pos, d, d] using hE (pos D p).1 (pos D p).2)
        · exact hd12
        · exact E.edgePair.apply_eq_of_apply_eq hd12
        · exact E.edgePair.apply_eq_of_apply_eq
            (by simpa [crossing_pos, d, hpe] using
              hE (pos D (D.edgePair.val p)).1 (pos D (D.edgePair.val p)).2)
      rw [hsym _ hB2_old hB2_d1, hsym _ hB1_old hB1_d1]
  · rw [resolveCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount]
    simp [D₁, D₂, c₁, c₂, hd1, hd2]
  · funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp

private theorem insertCircleClasp_resolve_data {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool) :
    let D' := D.insertCircleClasp p b
    let c : Fin (n + 2) := if b then (Fin.last n).castSucc else Fin.last (n + 1)
    let d : Fin (n + 1) := Fin.last n
    D'.detachedCircleCount c true = 0 ∧
    (D'.resolveCrossing c true).detachedCircleCount d true = 0 ∧
    (D'.resolveCrossing c true).resolveCrossing d false =
      ((D'.resolveCrossing c true).resolveCrossing d true).adjoinCircle ∧
    (D'.resolveCrossing c false).resolveCrossing d false =
      (D'.resolveCrossing c true).resolveCrossing d true ∧
    (D'.resolveCrossing c false).resolveCrossing d true =
      D.adjoinCircle.relabel D.halfEdge.symm (Equiv.refl _) := by
  intro D' c d
  have hpe : D.edgePair.val p ≠ p := D.edgePair.apply_ne p
  let D₁ := D.insertCircleClasp p true
  let c₁ : Fin (n + 2) := (Fin.last n).castSucc
  have hdB1 : D₁.detachedCircleCount c₁ false = 0 := by
    apply D₁.detachedCircleCount_eq_zero c₁ false
    intro k l; fin_cases k <;> fin_cases l <;> simp [D₁, c₁]
  have hB1_old := insertCircleClasp_resolveB_old_true D p
  have hB1_d0 : (D₁.resolveCrossing c₁ false).edgePair.val (crossingSlotEquiv (n + 1) (d, 0)) =
      liftPos D p :=
    (D₁.resolveCrossing c₁ false).edgePair.apply_eq_of_apply_eq
      (by simpa [crossing_pos, d, d] using hB1_old (pos D p).1 (pos D p).2)
  have hB1_d1 := insertCircleClasp_resolveB_d1_true D p
  have hB1_d2 : (D₁.resolveCrossing c₁ false).edgePair.val (crossingSlotEquiv (n + 1) (d, 2)) =
      crossingSlotEquiv (n + 1) (d, 1) :=
    (D₁.resolveCrossing c₁ false).edgePair.apply_eq_of_apply_eq hB1_d1
  have hB1_d3 : (D₁.resolveCrossing c₁ false).edgePair.val (crossingSlotEquiv (n + 1) (d, 3)) =
      liftPos D (D.edgePair.val p) :=
    (D₁.resolveCrossing c₁ false).edgePair.apply_eq_of_apply_eq
      (by simpa [crossing_pos, d, hpe] using
        hB1_old (pos D (D.edgePair.val p)).1 (pos D (D.edgePair.val p)).2)
  have hd_overB1 : (D₁.resolveCrossing c₁ false).overPair d = false := by
    simp [D₁, c₁, d]
  have hdB1_true : (D₁.resolveCrossing c₁ false).detachedCircleCount d true = 1 := by
    rw [detachedCircleCount_overFalse_true _ d hd_overB1]
    simp only [crossing_resolveCrossing, hB1_d0, hB1_d2]
    simp [d]
  have hdB1_false : (D₁.resolveCrossing c₁ false).detachedCircleCount d false = 0 := by
    rw [detachedCircleCount_overFalse_false _ d hd_overB1]
    simp only [crossing_resolveCrossing, hB1_d0, hB1_d2]
    simp [d]
  have hB1_edge (t : Bool) (i : Fin n) (k : Fin 4) :
      ((D₁.resolveCrossing c₁ false).resolveCrossing d t).edgePair.val
          (crossingSlotEquiv n (i, k)) =
        D.halfEdge.symm (D.edgePair.val (D.crossing i k)) := by
    rw [← crossingSlot_pos]
    by_cases hp : D.crossing i k = p
    · rw [hp]
      cases t
      · refine resolveCrossing_edgePair_selfLoop (D₁.resolveCrossing c₁ false) d false
          (m₁ := 0) (m₂ := 2) ?_ ?_ ?_
        · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
            hB1_old]; simp only [hp, ↓reduceIte]; rfl
        · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overB1]
          simpa [Equiv.swap_apply_def, d] using hB1_d1
        · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
            hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d3
      · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
          (D₁.resolveCrossing c₁ false)
          d true (m := 0) ?_ ?_
        · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
            hB1_old]; simp only [hp, ↓reduceIte]; rfl
        · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
            hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d3
    · by_cases hdp : D.crossing i k = D.edgePair.val p
      · rw [hdp, D.edgePair.apply_apply]
        cases t
        · refine resolveCrossing_edgePair_selfLoop (D₁.resolveCrossing c₁ false) d false
            (m₁ := 3) (m₂ := 1) ?_ ?_ ?_
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hB1_old]; rw [ite_of_false hp, ite_of_true hdp]
          · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overB1]
            simpa [Equiv.swap_apply_def] using hB1_d2
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d0
        · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (D₁.resolveCrossing c₁ false)
            d true (m := 3) ?_ ?_
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hB1_old]; rw [ite_of_false hp, ite_of_true hdp]
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hd_overB1]; simpa [Equiv.swap_apply_def] using hB1_d0
      · refine (D₁.resolveCrossing c₁ false).resolveCrossing_edgePair_val_of_edgePair_val_eq d t ?_
        rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
          crossing_resolveCrossing, crossing_resolveCrossing, hB1_old]
        rw [ite_of_false hp, ite_of_false hdp]; rfl
  have hB1_true : (D₁.resolveCrossing c₁ false).resolveCrossing d true =
      D.adjoinCircle.relabel D.halfEdge.symm (Equiv.refl _) := by
    apply PDCode.ext
    · rw [resolveCrossing_halfEdge]
      simpa using D.adjoinCircle.relabel_halfEdge_symm_halfEdge.symm
    · apply Subtype.ext; apply Equiv.ext; intro x
      obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [hB1_edge true]
      simp [relabel_edgePair, PerfectMatching.congr_val, crossing_apply]
    · simp [resolveCrossing_crossinglessComponentCount, hdB1, hdB1_true, D₁]
    · funext i
      simp [D₁, c₁, d, succAbove_last_eq_castSucc]
  have hB_eq : D'.resolveCrossing c false = D₁.resolveCrossing c₁ false := by
    cases b
    · exact insertCircleClasp_resolveB_eq D p
    · rfl
  cases b with
  | true =>
    simp only [D', c, ↓reduceIte] at hB_eq ⊢
    have hdA : D₁.detachedCircleCount c₁ true = 0 := by
      apply D₁.detachedCircleCount_eq_zero c₁ true
      intro k l; fin_cases k <;> fin_cases l <;> simp [D₁, c₁]
    have hDA_old : ∀ (i : Fin n) (k : Fin 4),
        (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
          if D.crossing i k = p then crossingSlotEquiv (n + 1) (d, 2)
          else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (d, 3)
          else liftPos D (D.edgePair.val (D.crossing i k)) := by
      intro i k
      by_cases hp : D.crossing i k = p
      · simp only [hp, ↓reduceIte]
        refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ true (m := 0) ?_ ?_
        · rw [succAbove_castSucc_last_castSucc, insertCircleClasp_crossing_old, hp,
            insertCircleClasp_crossing_first]; simp [D₁]
        · rw [succAbove_castSucc_last_last, insertCircleClasp_crossing_second]
          simp [D₁, c₁, Equiv.swap_apply_def]
      · simp only [hp, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
        · simp only [hdp, ↓reduceIte]
          refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ true ?_
          rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_last,
            insertCircleClasp_crossing_old, hdp, insertCircleClasp_crossing_second]; simp [D₁]
        · simp only [hdp, ↓reduceIte]
          refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq c₁ true ?_
          rw [succAbove_castSucc_last_castSucc, succAbove_castSucc_last_castSucc,
            insertCircleClasp_crossing_old, insertCircleClasp_crossing_old, crossing_pos]
          exact D.insertCircleClasp_edgePair_old p true hp hdp
    have hDA_d0 : (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 0)) =
        crossingSlotEquiv (n + 1) (d, 1) := by
      refine D₁.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₁ true (m := 3) ?_ ?_
      · rw [succAbove_castSucc_last_last, insertCircleClasp_crossing_second,
          insertCircleClasp_crossing_first]; simp [D₁]
      · rw [succAbove_castSucc_last_last, insertCircleClasp_crossing_second]
        simp [D₁, c₁, Equiv.swap_apply_def]
    have hDA_d1 : (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 1)) =
        crossingSlotEquiv (n + 1) (d, 0) :=
      (D₁.resolveCrossing c₁ true).edgePair.apply_eq_of_apply_eq hDA_d0
    have hDA_d2 : (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 2)) =
        liftPos D p :=
      (D₁.resolveCrossing c₁ true).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, d] using hDA_old (pos D p).1 (pos D p).2)
    have hDA_d3 : (D₁.resolveCrossing c₁ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 3)) =
        liftPos D (D.edgePair.val p) :=
      (D₁.resolveCrossing c₁ true).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, hpe] using
          hDA_old (pos D (D.edgePair.val p)).1 (pos D (D.edgePair.val p)).2)
    have hd_overA : (D₁.resolveCrossing c₁ true).overPair d = false := by
      simp [D₁, c₁, d]
    have hd00 : (D₁.resolveCrossing c₁ true).detachedCircleCount d true = 0 := by
      rw [detachedCircleCount_overFalse_true _ d hd_overA]
      simp only [crossing_resolveCrossing, hDA_d0, hDA_d2]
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
      rw [hB1_edge false, ← crossingSlot_pos]
      by_cases hp : D.crossing i k = p
      · rw [hp]
        cases t
        · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (D₁.resolveCrossing c₁ true)
            d false (m := 2) ?_ ?_
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hDA_old]; simp only [hp, ↓reduceIte]
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d3
        · refine resolveCrossing_edgePair_selfLoop (D₁.resolveCrossing c₁ true) d true
            (m₁ := 2) (m₂ := 0) ?_ ?_ ?_
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hDA_old]; simp only [hp, ↓reduceIte]
          · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overA]
            simpa [Equiv.swap_apply_def] using hDA_d1
          · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
              hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d3
      · by_cases hdp : D.crossing i k = D.edgePair.val p
        · rw [hdp, D.edgePair.apply_apply]
          cases t
          · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
              (D₁.resolveCrossing c₁ true)
              d false (m := 3) ?_ ?_
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hDA_old]; rw [ite_of_false hp, ite_of_true hdp]
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d2
          · refine resolveCrossing_edgePair_selfLoop (D₁.resolveCrossing c₁ true) d true
              (m₁ := 3) (m₂ := 1) ?_ ?_ ?_
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hDA_old]; rw [ite_of_false hp, ite_of_true hdp]
            · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overA]
              simpa [Equiv.swap_apply_def] using hDA_d0
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d2
        · refine (D₁.resolveCrossing c₁ true).resolveCrossing_edgePair_val_of_edgePair_val_eq d t ?_
          rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
            crossing_resolveCrossing, crossing_resolveCrossing, hDA_old]
          rw [ite_of_false hp, ite_of_false hdp]; rfl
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
        simp [resolveCrossing_crossinglessComponentCount, hdA, hd00, hdB1, hdB1_false]
      · funext i
        simp
  | false =>
    simp only [D', c] at hB_eq ⊢
    let D₂ := D.insertCircleClasp p false
    let c₂ : Fin (n + 2) := Fin.last (n + 1)
    have hdA : D₂.detachedCircleCount c₂ true = 0 := by
      apply D₂.detachedCircleCount_eq_zero c₂ true
      intro k l; fin_cases k <;> fin_cases l <;> simp [D₂, c₂]
    have hDA_old : ∀ (i : Fin n) (k : Fin 4),
        (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
          if D.crossing i k = p then crossingSlotEquiv (n + 1) (d, 0)
          else if D.crossing i k = D.edgePair.val p then crossingSlotEquiv (n + 1) (d, 1)
          else liftPos D (D.edgePair.val (D.crossing i k)) := by
      intro i k
      by_cases hp : D.crossing i k = p
      · simp only [hp, ↓reduceIte]
        refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ true ?_
        rw [succAbove_last_castSucc, succAbove_last_last,
          insertCircleClasp_crossing_old, hp, insertCircleClasp_crossing_first]; simp [D₂]
      · simp only [hp, ↓reduceIte]; by_cases hdp : D.crossing i k = D.edgePair.val p
        · simp only [hdp, ↓reduceIte]
          refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₂ true (m := 3) ?_ ?_
          · rw [succAbove_last_castSucc, insertCircleClasp_crossing_old, hdp,
              insertCircleClasp_crossing_second]; simp [D₂]
          · rw [succAbove_last_last, insertCircleClasp_crossing_first]
            simp [D₂, c₂, Equiv.swap_apply_def]
        · simp only [hdp, ↓reduceIte]
          refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq c₂ true ?_
          rw [succAbove_last_castSucc, succAbove_last_castSucc,
            insertCircleClasp_crossing_old, insertCircleClasp_crossing_old, crossing_pos]
          exact D.insertCircleClasp_edgePair_old p false hp hdp
    have hDA_d0 : (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 0)) =
        liftPos D p :=
      (D₂.resolveCrossing c₂ true).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, d] using hDA_old (pos D p).1 (pos D p).2)
    have hDA_d1 : (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 1)) =
        liftPos D (D.edgePair.val p) :=
      (D₂.resolveCrossing c₂ true).edgePair.apply_eq_of_apply_eq
        (by simpa [crossing_pos, d, hpe] using
          hDA_old (pos D (D.edgePair.val p)).1 (pos D (D.edgePair.val p)).2)
    have hDA_d2 : (D₂.resolveCrossing c₂ true).edgePair.val (crossingSlotEquiv (n + 1) (d, 2)) =
        crossingSlotEquiv (n + 1) (d, 3) := by
      refine D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c₂ true (m := 1) ?_ ?_
      · rw [succAbove_last_last, insertCircleClasp_crossing_first,
          insertCircleClasp_crossing_second]; simp [D₂]
      · rw [succAbove_last_last, insertCircleClasp_crossing_first]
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
      simp only [crossing_resolveCrossing, hDA_d0, hDA_d2]
      simp [d]
    have hDA_edge (t : Bool) (i : Fin n) (k : Fin 4) :
        ((D₂.resolveCrossing c₂ true).resolveCrossing d t).edgePair.val
            (crossingSlotEquiv n (i, k)) =
          ((D₁.resolveCrossing c₁ false).resolveCrossing d false).edgePair.val
            (crossingSlotEquiv n (i, k)) := by
      rw [hB1_edge false, ← crossingSlot_pos]
      by_cases hp : D.crossing i k = p
      · rw [hp]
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
      · by_cases hdp : D.crossing i k = D.edgePair.val p
        · rw [hdp, D.edgePair.apply_apply]
          cases t
          · refine PDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
              (D₂.resolveCrossing c₂ true)
              d false (m := 1) ?_ ?_
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hDA_old]; rw [ite_of_false hp, ite_of_true hdp]
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d0
          · refine resolveCrossing_edgePair_selfLoop (D₂.resolveCrossing c₂ true) d true
              (m₁ := 1) (m₂ := 3) ?_ ?_ ?_
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hDA_old]; rw [ite_of_false hp, ite_of_true hdp]
            · rw [crossing_resolveCrossing, crossing_resolveCrossing, hd_overA]
              simpa [Equiv.swap_apply_def] using hDA_d2
            · rw [succAbove_last_eq_castSucc, crossing_resolveCrossing, crossing_resolveCrossing,
                hd_overA]; simpa [Equiv.swap_apply_def] using hDA_d0
        · refine (D₂.resolveCrossing c₂ true).resolveCrossing_edgePair_val_of_edgePair_val_eq d t ?_
          rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
            crossing_resolveCrossing, crossing_resolveCrossing, hDA_old]
          rw [ite_of_false hp, ite_of_false hdp]; rfl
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
        simp [resolveCrossing_crossinglessComponentCount, hdA, hd00, hdB1, hdB1_false, D₁, D₂]
      · funext i
        simp [D₁, c₁, d]

/-- **Reidemeister II invariance (circle-arc clasp)** on the Khovanov bracket:
`⟦D.insertCircleClasp p b⟧ʲ⟦1⟧ ≅ ⟦D.adjoinCircle⟧ʲ⁻¹` in the homotopy category. -/
def insertCircleClaspBracketHomotopyIso {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool)
    (hD : D.IsPlanar) (hD' : (D.insertCircleClasp p b).IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (((D.insertCircleClasp p b).khovanovBracket hD' R j)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D.adjoinCircle.khovanovBracket ((isPlanar_adjoinCircle D).mpr hD) R (j - 1)) := by
  have ⟨hdA, hd00, h01, h11, h10⟩ := insertCircleClasp_resolve_data D p b
  let c : Fin (n + 2) := if b then (Fin.last n).castSucc else Fin.last (n + 1)
  let d : Fin (n + 1) := Fin.last n
  exact bracketHomotopyIsoOfClaspEq c d h01 h11
    ((ResolutionEquiv.relabel D.adjoinCircle D.halfEdge.symm (Equiv.refl _)).trans
      (ResolutionEquiv.ofEq h10.symm))
    (by simp) hdA hd00 hD' ((isPlanar_adjoinCircle D).mpr hD) R j

end InsertCircleClasp

/-! ### 3. Clasp adjunction between two crossing-free circles (`PDCode.adjoinTwoCircleClasp`) -/

section AdjoinTwoCircleClasp

private theorem castAdd_two_eq {n : ℕ} (i : Fin n) :
    Fin.castAdd 2 i = i.castSucc.castSucc :=
  Fin.ext rfl

private theorem natAdd_zero_eq {n : ℕ} : Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc :=
  Fin.ext rfl

private theorem natAdd_one_eq {n : ℕ} : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) :=
  Fin.ext rfl

private theorem mk_crossing_eq_of_card_circlesAt_eq_one {n : ℕ} (D : PDCode n)
    (s : Fin n → Bool) (c : Fin n) (ht : #(D.circlesAt s c) = 1) (k₁ k₂ : Fin 4) :
    (⟦D.crossing c k₁⟧ : D.CrossingCircle s) = ⟦D.crossing c k₂⟧ := by
  have h1 : (⟦D.crossing c k₁⟧ : D.CrossingCircle s) ∈ D.circlesAt s c :=
    D.mem_circlesAt.mpr ⟨k₁, rfl⟩
  have h2 : (⟦D.crossing c k₂⟧ : D.CrossingCircle s) ∈ D.circlesAt s c :=
    D.mem_circlesAt.mpr ⟨k₂, rfl⟩
  exact Finset.card_le_one.mp (le_of_eq ht) _ h1 _ h2

private theorem mk_edgePair_val_eq {n : ℕ} (D : PDCode n) (s : Fin n → Bool) (x : Fin (4 * n)) :
    (⟦D.edgePair.val x⟧ : D.CrossingCircle s) = ⟦x⟧ :=
  Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl)))

private theorem adjoinTwoCircleClasp_resolve_data {n : ℕ} (D : PDCode n) (b : Bool) :
    let D' := D.adjoinTwoCircleClasp b
    let c : Fin (n + 2) := if b then (Fin.last n).castSucc else Fin.last (n + 1)
    let d : Fin (n + 1) := Fin.last n
    D'.detachedCircleCount c true = 0 ∧
    D'.detachedCircleCount c false = 0 ∧
    (D'.resolveCrossing c true).detachedCircleCount d true = 1 ∧
    (D'.resolveCrossing c true).detachedCircleCount d false = 2 ∧
    (D'.resolveCrossing c false).detachedCircleCount d false = 1 ∧
    (∀ k : Fin 4, D'.edgePair.val (D'.crossing (c.succAbove d) k) = D'.crossing c k.rev) ∧
    (D'.resolveCrossing c true).resolveCrossing d false =
      ((D'.resolveCrossing c true).resolveCrossing d true).adjoinCircle ∧
    (D'.resolveCrossing c false).resolveCrossing d false =
      (D'.resolveCrossing c true).resolveCrossing d true ∧
    (D'.resolveCrossing c false).resolveCrossing d true =
      D.adjoinCircle.adjoinCircle.relabel D.halfEdge.symm (Equiv.refl _) := by
  intro D' c d
  let a : Fin 2 := if b then 0 else 1
  have hc_eq : c = Fin.natAdd n a := by
    cases b <;> simp [c, a, natAdd_zero_eq, natAdd_one_eq]
  have hd_eq : c.succAbove d = Fin.natAdd n a.rev := by
    cases b <;>
      simp [c, d, a, succAbove_last_last, natAdd_zero_eq, natAdd_one_eq]
  have hcast_eq : ∀ i : Fin n, c.succAbove i.castSucc = Fin.castAdd 2 i := by
    intro i; cases b <;>
      simp [c, castAdd_two_eq]
  have hover_c : D'.overPair c = true := by
    rw [hc_eq]; cases b <;> simp [D', adjoinTwoCircleClasp_def, a]
  have hover_d : D'.overPair (c.succAbove d) = false := by
    rw [hd_eq]; cases b <;> simp [D', adjoinTwoCircleClasp_def, a]
  have hedge_old : ∀ (i : Fin n) (k : Fin 4),
      D'.edgePair.val (D'.crossing (Fin.castAdd 2 i) k) =
        D'.crossing (Fin.castAdd 2 (pos D (D.edgePair.val (D.crossing i k))).1)
          (pos D (D.edgePair.val (D.crossing i k))).2 := by
    intro i k
    dsimp only [D']
    rw [adjoinTwoCircleClasp_def, crossing_disjointUnion_castAdd, crossing_disjointUnion_castAdd,
      crossing_pos]
    simp [disjointUnion_edgePair_val]
  have hedge_clasp : ∀ (u : Fin 2) (k : Fin 4),
      D'.edgePair.val (D'.crossing (Fin.natAdd n u) k) =
        D'.crossing (Fin.natAdd n u.rev) k.rev := by
    intro u k
    dsimp only [D']
    rw [adjoinTwoCircleClasp_def, crossing_disjointUnion_natAdd, crossing_disjointUnion_natAdd]
    simp [disjointUnion_edgePair_val, crossing_apply]
  have hedge_cd : ∀ k : Fin 4,
      D'.edgePair.val (D'.crossing (c.succAbove d) k) = D'.crossing c k.rev := by
    intro k; rw [hd_eq, hc_eq, hedge_clasp, Fin.rev_rev]
  have hedge_dc : ∀ k : Fin 4,
      D'.edgePair.val (D'.crossing c k) = D'.crossing (c.succAbove d) k.rev := by
    intro k; rw [hd_eq, hc_eq, hedge_clasp]
  have hdet_c (t : Bool) : D'.detachedCircleCount c t = 0 := by
    apply D'.detachedCircleCount_eq_zero c t
    intro k l
    rw [hedge_dc]
    intro h
    rw [crossing_apply, crossing_apply] at h
    have hcr := congrArg Prod.fst ((crossingSlotEquiv (n + 2)).injective (D'.halfEdge.injective h))
    exact (Fin.succAbove_ne c d) hcr
  have hDA_old : ∀ (i : Fin n) (k : Fin 4),
      (D'.resolveCrossing c true).edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
        liftPos D (D.edgePair.val (D.crossing i k)) := by
    intro i k
    refine D'.resolveCrossing_edgePair_val_of_edgePair_val_eq c true ?_
    rw [hcast_eq, hcast_eq, hedge_old]
  have hDB_old : ∀ (i : Fin n) (k : Fin 4),
      (D'.resolveCrossing c false).edgePair.val (crossingSlotEquiv (n + 1) (i.castSucc, k)) =
        liftPos D (D.edgePair.val (D.crossing i k)) := by
    intro i k
    refine D'.resolveCrossing_edgePair_val_of_edgePair_val_eq c false ?_
    rw [hcast_eq, hcast_eq, hedge_old]
  have hDA_d : ∀ k : Fin 4,
      (D'.resolveCrossing c true).edgePair.val (crossingSlotEquiv (n + 1) (d, k)) =
        crossingSlotEquiv (n + 1) (d, ![1, 0, 3, 2] k) := by
    intro k
    refine D'.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c true (m := k.rev)
      (hedge_cd k) ?_
    rw [hover_c]
    fin_cases k
    · simpa [Equiv.swap_apply_def] using hedge_dc 2
    · simpa [Equiv.swap_apply_def] using hedge_dc 3
    · simpa [Equiv.swap_apply_def] using hedge_dc 0
    · simpa [Equiv.swap_apply_def] using hedge_dc 1
  have hDB_d : ∀ k : Fin 4,
      (D'.resolveCrossing c false).edgePair.val (crossingSlotEquiv (n + 1) (d, k)) =
        crossingSlotEquiv (n + 1) (d, ![3, 2, 1, 0] k) := by
    intro k
    refine D'.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c false (m := k.rev)
      (hedge_cd k) ?_
    rw [hover_c]
    fin_cases k
    · simpa [Equiv.swap_apply_def] using hedge_dc 0
    · simpa [Equiv.swap_apply_def] using hedge_dc 1
    · simpa [Equiv.swap_apply_def] using hedge_dc 2
    · simpa [Equiv.swap_apply_def] using hedge_dc 3
  have hd_overA : (D'.resolveCrossing c true).overPair d = false := by simpa using hover_d
  have hd_overB : (D'.resolveCrossing c false).overPair d = false := by simpa using hover_d
  have hd00 : (D'.resolveCrossing c true).detachedCircleCount d true = 1 := by
    rw [detachedCircleCount_overFalse_true _ d hd_overA]
    simp [hDA_d]
  have hd01 : (D'.resolveCrossing c true).detachedCircleCount d false = 2 := by
    rw [detachedCircleCount_overFalse_false _ d hd_overA]
    simp [hDA_d]
  have hd10 : (D'.resolveCrossing c false).detachedCircleCount d true = 2 := by
    rw [detachedCircleCount_overFalse_true _ d hd_overB]
    simp [hDB_d]
  have hd11 : (D'.resolveCrossing c false).detachedCircleCount d false = 1 := by
    rw [detachedCircleCount_overFalse_false _ d hd_overB]
    simp [hDB_d]
  have hres_edge (t₁ t₂ : Bool) (i : Fin n) (k : Fin 4) :
      ((D'.resolveCrossing c t₁).resolveCrossing d t₂).edgePair.val
          (crossingSlotEquiv n (i, k)) =
        D.halfEdge.symm (D.edgePair.val (D.crossing i k)) := by
    rw [← crossingSlot_pos]
    refine (D'.resolveCrossing c t₁).resolveCrossing_edgePair_val_of_edgePair_val_eq d t₂ ?_
    rw [succAbove_last_eq_castSucc, succAbove_last_eq_castSucc,
      crossing_resolveCrossing, crossing_resolveCrossing]
    cases t₁
    · exact hDB_old i k
    · exact hDA_old i k
  refine ⟨hdet_c true, hdet_c false, hd00, hd01, hd11, hedge_cd, ?_, ?_, ?_⟩
  · apply PDCode.ext
    · simp
    · apply Subtype.ext; apply Equiv.ext; intro x
      obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [adjoinCircle_edgePair, hres_edge true false, hres_edge true true]
    · simp [resolveCrossing_crossinglessComponentCount, hd00, hd01]
    · funext i; simp
  · apply PDCode.ext
    · simp
    · apply Subtype.ext; apply Equiv.ext; intro x
      obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [hres_edge false false, hres_edge true true]
    · simp [resolveCrossing_crossinglessComponentCount, hdet_c, hd00, hd11]
    · funext i
      simp
  · apply PDCode.ext
    · rw [resolveCrossing_halfEdge]
      simpa using D.adjoinCircle.adjoinCircle.relabel_halfEdge_symm_halfEdge.symm
    · apply Subtype.ext; apply Equiv.ext; intro x
      obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [hres_edge false true]
      simp [relabel_edgePair, PerfectMatching.congr_val, crossing_apply]
    · have h1 := hdet_c false
      rw [resolveCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount,
        h1, hd10]
      simp [D', adjoinTwoCircleClasp_def]
    · funext i
      simp [d, succAbove_last_eq_castSucc, hcast_eq, D', adjoinTwoCircleClasp_def]

/-- **Reidemeister II invariance (two-circle clasp)** on the Khovanov bracket:
`⟦D.adjoinTwoCircleClasp b⟧ʲ⟦1⟧ ≅ ⟦D.adjoinCircle.adjoinCircle⟧ʲ⁻¹` in the homotopy category. -/
def adjoinTwoCircleClaspBracketHomotopyIso {n : ℕ} (D : PDCode n) (b : Bool)
    (hD : D.IsPlanar) (hD' : (D.adjoinTwoCircleClasp b).IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (((D.adjoinTwoCircleClasp b).khovanovBracket hD' R j)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D.adjoinCircle.adjoinCircle.khovanovBracket
          ((isPlanar_adjoinCircle _).mpr ((isPlanar_adjoinCircle D).mpr hD)) R (j - 1)) := by
  have ⟨hdA, hdB, hd00, hd01, hd11, hedge_cd, h01, h11, h10⟩ :=
    adjoinTwoCircleClasp_resolve_data D b
  let D' := D.adjoinTwoCircleClasp b
  let c : Fin (n + 2) := if b then (Fin.last n).castSucc else Fin.last (n + 1)
  let d : Fin (n + 1) := Fin.last n
  let E := (D'.resolveCrossing c true).resolveCrossing d true
  have hE : E.IsPlanar := (hD'.resolveCrossing _ c true).resolveCrossing _ d true
  have hDt : D.adjoinCircle.adjoinCircle.IsPlanar :=
    (isPlanar_adjoinCircle _).mpr ((isPlanar_adjoinCircle D).mpr hD)
  refine bracketHomotopyIsoOfClaspSquare c d
    (ResolutionEquiv.refl E) (by simp)
    (ResolutionEquiv.ofEq h01.symm) (by simp)
    ((ResolutionEquiv.relabel D.adjoinCircle.adjoinCircle D.halfEdge.symm (Equiv.refl _)).trans
      (ResolutionEquiv.ofEq h10.symm)) (by simp)
    (ResolutionEquiv.ofEq h11.symm) (by simp)
    hD' hE hDt R j ?_ ?_
  · intro S C ht
    rcases C with q | i
    · refine Quotient.inductionOn q fun x ↦ ?_
      obtain ⟨⟨m, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk, resolvedCircleCongr_ofEq_inl_mk,
        resolveCrossingCubeCircleEquiv_inl_mk]
      simp only [ResolutionEquiv.refl_smoothingEquiv, SmoothingEquiv.resolvedCircleCongr_refl,
        Equiv.refl_apply]
      rw [resolveCrossingCubeCircleEquiv_inl_mk, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
    · by_cases hi : i.val < (D'.resolveCrossing c true).crossinglessComponentCount
      · let i' : Fin (D'.resolveCrossing c true).crossinglessComponentCount := ⟨i.val, hi⟩
        have hcast01 :
            ((finCongr E.adjoinCircle_crossinglessComponentCount).symm i.castSucc).cast
                (congrArg PDCode.crossinglessComponentCount h01.symm) =
            (Fin.castAdd ((D'.resolveCrossing c true).detachedCircleCount d false) i').cast
              ((D'.resolveCrossing c true).resolveCrossing_crossinglessComponentCount
                d false).symm :=
          Fin.ext rfl
        have hcast00 :
            i = (Fin.castAdd ((D'.resolveCrossing c true).detachedCircleCount d true) i').cast
              ((D'.resolveCrossing c true).resolveCrossing_crossinglessComponentCount
                d true).symm :=
          Fin.ext rfl
        rw [adjoinCircleResolvedCircleEquiv_symm_inl_inr, resolvedCircleCongr_ofEq_inr, hcast01,
          resolveCrossingCubeCircleEquiv_inr_castAdd]
        simp only [ResolutionEquiv.refl_smoothingEquiv, SmoothingEquiv.resolvedCircleCongr_refl,
          Equiv.refl_apply]
        rw [hcast00, resolveCrossingCubeCircleEquiv_inr_castAdd]
        exact (D'.resolveCrossing c true).saddleResolvedCircleMap_inr
          (cubeState_resolveCrossingVertex_eq_of_ne d false true S) ht i'
      · have hival : i.val = (D'.resolveCrossing c true).crossinglessComponentCount := by
          have hi2 : i.val < (D'.resolveCrossing c true).crossinglessComponentCount + 1 :=
            lt_of_lt_of_eq i.isLt (by
              dsimp only [E]
              rw [resolveCrossing_crossinglessComponentCount, hd00])
          omega
        let z1 : Fin ((D'.resolveCrossing c true).detachedCircleCount d true) :=
          ⟨0, by dsimp only [D', c, d]; omega⟩
        let z2 : Fin ((D'.resolveCrossing c true).detachedCircleCount d false) :=
          ⟨0, by dsimp only [D', c, d]; omega⟩
        have hcast01 :
            ((finCongr E.adjoinCircle_crossinglessComponentCount).symm i.castSucc).cast
                (congrArg PDCode.crossinglessComponentCount h01.symm) =
            (Fin.natAdd (D'.resolveCrossing c true).crossinglessComponentCount z2).cast
              ((D'.resolveCrossing c true).resolveCrossing_crossinglessComponentCount
                d false).symm :=
          Fin.ext (by simp [z2, hival])
        have hcast00 :
            i = (Fin.natAdd (D'.resolveCrossing c true).crossinglessComponentCount z1).cast
              ((D'.resolveCrossing c true).resolveCrossing_crossinglessComponentCount
                d true).symm :=
          Fin.ext (by simp [z1, hival])
        rw [adjoinCircleResolvedCircleEquiv_symm_inl_inr, resolvedCircleCongr_ofEq_inr, hcast01]
        simp only [ResolutionEquiv.refl_smoothingEquiv, SmoothingEquiv.resolvedCircleCongr_refl,
          Equiv.refl_apply]
        rw [hcast00]
        dsimp only [E]
        rw [resolveCrossingCubeCircleEquiv_inr_natAdd, resolveCrossingCubeCircleEquiv_inr_natAdd,
          saddleResolvedCircleMap_inl, saddleCircleMap_mk]
        exact congrArg Sum.inl (mk_crossing_eq_of_card_circlesAt_eq_one _ _ d ht _ _)
  · intro S C ht
    rcases C with q | i
    · refine Quotient.inductionOn q fun x ↦ ?_
      obtain ⟨⟨m, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk, resolvedCircleCongr_ofEq_inl_mk,
        resolvedCircleCongr_ofEq_inl_mk]
      simp only [twoCrossingCubeCircleEquiv_apply, resolveCrossingCubeCircleEquiv_inl_mk,
        crossing_resolveCrossing, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
    · by_cases hi : i.val < D'.crossinglessComponentCount
      · let iD : Fin D'.crossinglessComponentCount := ⟨i.val, hi⟩
        have hcastA :
            ((finCongr E.adjoinCircle_crossinglessComponentCount).symm i.castSucc).cast
                (congrArg PDCode.crossinglessComponentCount h01.symm) =
            (Fin.castAdd ((D'.resolveCrossing c true).detachedCircleCount d false)
              ((Fin.castAdd (D'.detachedCircleCount c true) iD).cast
                (D'.resolveCrossing_crossinglessComponentCount c true).symm)).cast
              ((D'.resolveCrossing c true).resolveCrossing_crossinglessComponentCount
                d false).symm :=
          Fin.ext rfl
        have hcastB :
            i.cast (congrArg PDCode.crossinglessComponentCount h11.symm) =
            (Fin.castAdd ((D'.resolveCrossing c false).detachedCircleCount d false)
              ((Fin.castAdd (D'.detachedCircleCount c false) iD).cast
                (D'.resolveCrossing_crossinglessComponentCount c false).symm)).cast
              ((D'.resolveCrossing c false).resolveCrossing_crossinglessComponentCount
                d false).symm :=
          Fin.ext rfl
        rw [adjoinCircleResolvedCircleEquiv_symm_inl_inr, resolvedCircleCongr_ofEq_inr,
          resolvedCircleCongr_ofEq_inr, hcastA, hcastB]
        simp only [twoCrossingCubeCircleEquiv_apply, resolveCrossingCubeCircleEquiv_inr_castAdd]
        exact D'.saddleResolvedCircleMap_inr
          (cubeState_resolveCrossingVertex_eq_of_ne c true false (resolveCrossingVertex d false S))
          ht iD
      · have hival : i.val = D'.crossinglessComponentCount := by
          have hi2 : i.val < D'.crossinglessComponentCount + 1 :=
            lt_of_lt_of_eq i.isLt (by
              dsimp only [E, D', c, d]
              rw [resolveCrossing_crossinglessComponentCount,
                resolveCrossing_crossinglessComponentCount, hdA, hd00, add_zero])
          omega
        let zA : Fin ((D'.resolveCrossing c true).detachedCircleCount d false) :=
          ⟨0, by dsimp only [D', c, d]; omega⟩
        let zB : Fin ((D'.resolveCrossing c false).detachedCircleCount d false) :=
          ⟨0, by dsimp only [D', c, d]; omega⟩
        have hcastA :
            ((finCongr E.adjoinCircle_crossinglessComponentCount).symm i.castSucc).cast
                (congrArg PDCode.crossinglessComponentCount h01.symm) =
            (Fin.natAdd (D'.resolveCrossing c true).crossinglessComponentCount zA).cast
              ((D'.resolveCrossing c true).resolveCrossing_crossinglessComponentCount
                d false).symm :=
          Fin.ext (by
            simp only [Fin.val_cast, Fin.val_castSucc, finCongr_symm_apply, Fin.val_natAdd, zA,
              add_zero, resolveCrossing_crossinglessComponentCount, hival]
            dsimp only [D', c]
            omega)
        have hcastB :
            i.cast (congrArg PDCode.crossinglessComponentCount h11.symm) =
            (Fin.natAdd (D'.resolveCrossing c false).crossinglessComponentCount zB).cast
              ((D'.resolveCrossing c false).resolveCrossing_crossinglessComponentCount
                d false).symm :=
          Fin.ext (by
            simp only [Fin.val_cast, Fin.val_natAdd, zB, add_zero,
              resolveCrossing_crossinglessComponentCount, hival]
            dsimp only [D', c]
            omega)
        rw [adjoinCircleResolvedCircleEquiv_symm_inl_inr, resolvedCircleCongr_ofEq_inr,
          resolvedCircleCongr_ofEq_inr, hcastA, hcastB]
        simp only [twoCrossingCubeCircleEquiv_apply, resolveCrossingCubeCircleEquiv_inr_natAdd,
          crossing_resolveCrossing, resolveCrossingCubeCircleEquiv_inl_mk,
          saddleResolvedCircleMap_inl, saddleCircleMap_mk]
        apply congrArg Sum.inl
        rw [← mk_edgePair_val_eq D' _ (D'.crossing (c.succAbove d) _),
          ← mk_edgePair_val_eq D' _ (D'.crossing (c.succAbove d) _),
          hedge_cd, hedge_cd]
        exact mk_crossing_eq_of_card_circlesAt_eq_one D' _ c ht _ _

end AdjoinTwoCircleClasp

end PaperLib.KhovanovReidemeister
